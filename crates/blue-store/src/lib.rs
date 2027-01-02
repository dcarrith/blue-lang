//! Content-Addressed Incremental Compilation & Verification Store (`SHA-256` Merkle Cache).
//!
//! Inspired by Blood (`anomalyco/blood`) and Unison: every canonicalized definition and
//! puzzle compilation unit is indexed by its domain-separated `SHA-256` structural hash,
//! enabling `< 5 ms` incremental checks/rebuilds and persisting Z3 proof certificates.

use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};
use std::collections::BTreeMap;
use std::fs;
use std::io::Write;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};
#[cfg(unix)]
use std::sync::OnceLock;

static TMP_SEQ: AtomicU64 = AtomicU64::new(1);

#[cfg(unix)]
fn current_euid() -> u32 {
    static EUID: OnceLock<u32> = OnceLock::new();
    *EUID.get_or_init(|| {
        use std::os::unix::fs::MetadataExt;
        let tmp_base = std::env::temp_dir();
        for attempt in 0..16u32 {
            let probe = tmp_base.join(format!(
                ".blue-euid-probe-{}-{attempt}",
                std::process::id()
            ));
            if let Ok(f) = fs::OpenOptions::new()
                .write(true)
                .create_new(true)
                .open(&probe)
            {
                let uid = f.metadata().map(|m| m.uid()).unwrap_or(0);
                drop(f);
                let _ = fs::remove_file(&probe);
                return uid;
            }
        }
        std::env::current_exe()
            .ok()
            .and_then(|p| fs::metadata(p).ok())
            .map(|m| m.uid())
            .unwrap_or(0)
    })
}

fn sha256tree_serialized_clvm(buf: &[u8]) -> Option<[u8; 32]> {
    fn walk(buf: &[u8], pos: &mut usize, depth: usize) -> Option<[u8; 32]> {
        if depth > 2048 || *pos >= buf.len() {
            return None;
        }
        let b = buf[*pos];
        *pos += 1;
        if b == 0xff {
            let l = walk(buf, pos, depth + 1)?;
            let r = walk(buf, pos, depth + 1)?;
            let mut h = Sha256::new();
            h.update([0x02]);
            h.update(l);
            h.update(r);
            return Some(h.finalize().into());
        }
        if b == 0x80 {
            let mut h = Sha256::new();
            h.update([0x01]);
            return Some(h.finalize().into());
        }
        if b <= 0x7f {
            let mut h = Sha256::new();
            h.update([0x01, b]);
            return Some(h.finalize().into());
        }
        let len: usize = if (b & 0xc0) == 0x80 {
            (b & 0x3f) as usize
        } else if (b & 0xe0) == 0xc0 {
            if *pos >= buf.len() {
                return None;
            }
            let b1 = buf[*pos] as usize;
            *pos += 1;
            (((b & 0x1f) as usize) << 8) | b1
        } else if (b & 0xf0) == 0xe0 {
            if *pos + 1 >= buf.len() {
                return None;
            }
            let n = (((b & 0x0f) as usize) << 16)
                | ((buf[*pos] as usize) << 8)
                | (buf[*pos + 1] as usize);
            *pos += 2;
            n
        } else if (b & 0xf8) == 0xf0 {
            if *pos + 2 >= buf.len() {
                return None;
            }
            let n = (((b & 0x07) as usize) << 24)
                | ((buf[*pos] as usize) << 16)
                | ((buf[*pos + 1] as usize) << 8)
                | (buf[*pos + 2] as usize);
            *pos += 3;
            n
        } else if (b & 0xfc) == 0xf8 {
            if *pos + 3 >= buf.len() {
                return None;
            }
            let n64 = (((b & 0x03) as u64) << 32)
                | ((buf[*pos] as u64) << 24)
                | ((buf[*pos + 1] as u64) << 16)
                | ((buf[*pos + 2] as u64) << 8)
                | (buf[*pos + 3] as u64);
            *pos += 4;
            usize::try_from(n64).ok()?
        } else {
            return None;
        };
        let end = pos.checked_add(len)?;
        if end > buf.len() {
            return None;
        }
        let mut h = Sha256::new();
        h.update([0x01]);
        h.update(&buf[*pos..end]);
        *pos = end;
        Some(h.finalize().into())
    }
    let mut pos = 0usize;
    let root = walk(buf, &mut pos, 0)?;
    (pos == buf.len()).then_some(root)
}

fn verify_cached_artifact_integrity(expected_key: &str, art: &CachedArtifact) -> bool {
    if art.content_hash != expected_key {
        return false;
    }
    let Ok(clvm_bytes) = hex::decode(art.clvm_hex.trim()) else {
        return false;
    };
    if clvm_bytes.len() != art.puzzle_bytes {
        return false;
    }
    let Some(actual_hash) = sha256tree_serialized_clvm(&clvm_bytes) else {
        return false;
    };
    let expected_mod = art.mod_hash.trim_start_matches("0x");
    if !hex::encode(actual_hash).eq_ignore_ascii_case(expected_mod) {
        return false;
    }
    if let Some(ref cj) = art.compiled_json {
        if let Ok(val) = serde_json::from_str::<serde_json::Value>(cj) {
            let cj_mod = val
                .get("mod_hash")
                .and_then(|v| v.as_str())
                .unwrap_or("")
                .trim_start_matches("0x");
            let cj_hex = val.get("clvm_hex").and_then(|v| v.as_str()).unwrap_or("");
            if !cj_mod.eq_ignore_ascii_case(expected_mod)
                || !cj_hex.eq_ignore_ascii_case(art.clvm_hex.trim())
            {
                return false;
            }
        } else {
            return false;
        }
    }
    true
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct CachedArtifact {
    pub content_hash: String,
    pub module_name: String,
    pub mod_hash: String,
    pub clvm_hex: String,
    pub puzzle_bytes: usize,
    pub verified_invariants: Vec<String>,
    pub erased_guards: usize,
    #[serde(default)]
    pub compiled_json: Option<String>,
    #[serde(default)]
    pub hf2_bytes: Option<usize>,
}

#[derive(Debug, Default)]
pub struct IncrementalStore {
    root_dir: Option<PathBuf>,
    memory_cache: BTreeMap<String, CachedArtifact>,
}

impl IncrementalStore {
    pub fn open(root_dir: impl AsRef<Path>) -> Result<Self, String> {
        let dir = root_dir.as_ref().to_path_buf();
        if let Ok(sym_meta) = fs::symlink_metadata(&dir) {
            if sym_meta.file_type().is_symlink() {
                return Err(format!(
                    "refusing symlink incremental store directory {}",
                    dir.display()
                ));
            }
        }
        #[cfg(unix)]
        {
            use std::os::unix::fs::{DirBuilderExt, MetadataExt, PermissionsExt};
            let mut builder = fs::DirBuilder::new();
            builder.recursive(true).mode(0o700);
            builder.create(&dir).map_err(|e| {
                format!("failed to create incremental store {}: {e}", dir.display())
            })?;
            let meta = fs::symlink_metadata(&dir).map_err(|e| {
                format!("failed to inspect incremental store {}: {e}", dir.display())
            })?;
            if meta.file_type().is_symlink() || !meta.is_dir() {
                return Err(format!(
                    "incremental store {} must be a real directory (not a symlink)",
                    dir.display()
                ));
            }
            let my_uid = current_euid();
            if meta.uid() != my_uid {
                return Err(format!(
                    "refusing incremental store {} owned by uid {} (expected euid {my_uid})",
                    dir.display(),
                    meta.uid()
                ));
            }
            if (meta.permissions().mode() & 0o077) != 0 {
                fs::set_permissions(&dir, fs::Permissions::from_mode(0o700)).map_err(|e| {
                    format!(
                        "failed to enforce 0700 permissions on incremental store {}: {e}",
                        dir.display()
                    )
                })?;
            }
        }
        #[cfg(not(unix))]
        {
            fs::create_dir_all(&dir)
                .map_err(|e| format!("failed to create incremental store {}: {e}", dir.display()))?;
        }
        let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let probe_path = dir.join(format!(".write-probe-{}-{seq}", std::process::id()));
        let mut probe_opts = fs::OpenOptions::new();
        probe_opts.write(true).create_new(true);
        #[cfg(unix)]
        {
            use std::os::unix::fs::OpenOptionsExt;
            probe_opts.mode(0o600);
        }
        let mut pf = probe_opts.open(&probe_path).map_err(|e| {
            format!(
                "incremental store {} is not writable: {e}",
                dir.display()
            )
        })?;
        pf.write_all(b"ok")
            .map_err(|e| format!("incremental store {} write failed: {e}", dir.display()))?;
        drop(pf);
        let _ = fs::remove_file(&probe_path);
        Ok(Self {
            root_dir: Some(dir),
            memory_cache: BTreeMap::new(),
        })
    }

    /// Opens an incremental cache store honoring `BLUE_CACHE_DIR` and falling back
    /// transparently to UID-scoped `std::env::temp_dir().join("blue-cache-uid-<euid>")` (`0o700`)
    /// or `Self::in_memory()` when running inside a `readOnlyRootFilesystem: true` container.
    pub fn open_resilient(preferred_dir: impl AsRef<Path>) -> Self {
        if let Ok(raw_env) = std::env::var("BLUE_CACHE_DIR") {
            let trimmed = raw_env.trim();
            if trimmed.eq_ignore_ascii_case("none")
                || trimmed.eq_ignore_ascii_case("memory")
                || trimmed == "0"
            {
                return Self::in_memory();
            }
            if !trimmed.is_empty() {
                if let Ok(store) = Self::open(PathBuf::from(trimmed)) {
                    return store;
                }
            }
        } else if let Ok(store) = Self::open(preferred_dir) {
            return store;
        }

        #[cfg(unix)]
        let tmp_fallback = std::env::temp_dir().join(format!("blue-cache-uid-{}", current_euid()));
        #[cfg(not(unix))]
        let tmp_fallback = std::env::temp_dir().join("blue-cache");
        Self::open(tmp_fallback).unwrap_or_else(|_| Self::in_memory())
    }

    pub fn in_memory() -> Self {
        Self {
            root_dir: None,
            memory_cache: BTreeMap::new(),
        }
    }

    /// Compute canonical domain-separated `SHA-256` key over compiler version, opt mode, solver identity, and normalized AST.
    pub fn compute_key(compiler_tag: &str, opt_mode: &str, canonical_ir: &[u8]) -> String {
        let mut hasher = Sha256::new();
        hasher.update(b"BLUE-STORE-v0.2\0");
        hasher.update(compiler_tag.as_bytes());
        hasher.update([0]);
        hasher.update(opt_mode.as_bytes());
        hasher.update([0]);
        if let Ok(z3_env) = std::env::var("Z3_BIN") {
            hasher.update(z3_env.trim().as_bytes());
        }
        hasher.update([0]);
        hasher.update(canonical_ir);
        hex::encode(hasher.finalize())
    }

    pub fn get(&mut self, content_hash: &str) -> Option<CachedArtifact> {
        if let Some(hit) = self.memory_cache.get(content_hash) {
            if verify_cached_artifact_integrity(content_hash, hit) {
                return Some(hit.clone());
            }
            self.memory_cache.remove(content_hash);
            return None;
        }
        if !content_hash
            .chars()
            .all(|c| c.is_ascii_hexdigit() || c == '_' || c == '-')
        {
            return None;
        }
        let dir = self.root_dir.as_ref()?;
        let path = dir.join(format!("{content_hash}.json"));
        let sym_meta = fs::symlink_metadata(&path).ok()?;
        if sym_meta.file_type().is_symlink() || !sym_meta.is_file() {
            return None;
        }
        #[cfg(unix)]
        {
            use std::os::unix::fs::MetadataExt;
            if sym_meta.uid() != current_euid() {
                return None;
            }
        }
        let bytes = fs::read(&path).ok()?;
        let artifact: CachedArtifact = serde_json::from_slice(&bytes).ok()?;
        if !verify_cached_artifact_integrity(content_hash, &artifact) {
            let _ = fs::remove_file(&path);
            return None;
        }
        self.memory_cache
            .insert(content_hash.to_string(), artifact.clone());
        Some(artifact)
    }

    pub fn put(&mut self, artifact: CachedArtifact) -> Result<(), String> {
        let key = artifact.content_hash.clone();
        if let Some(dir) = &self.root_dir {
            let path = dir.join(format!("{key}.json"));
            if let Ok(sym_meta) = fs::symlink_metadata(&path) {
                if sym_meta.file_type().is_symlink() {
                    return Err(format!(
                        "refusing to overwrite symlink cache entry {}",
                        path.display()
                    ));
                }
            }
            let json = serde_json::to_vec_pretty(&artifact)
                .map_err(|e| format!("serialize cache entry failed: {e}"))?;
            let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
            let tmp_path = dir.join(format!(".tmp-{key}-{}-{seq}", std::process::id()));
            let mut opts = fs::OpenOptions::new();
            opts.write(true).create_new(true);
            #[cfg(unix)]
            {
                use std::os::unix::fs::OpenOptionsExt;
                opts.mode(0o600);
            }
            match opts.open(&tmp_path) {
                Ok(mut f) => {
                    if let Err(err) = f.write_all(&json).and_then(|_| fs::rename(&tmp_path, &path)) {
                        let _ = fs::remove_file(&tmp_path);
                        if err.kind() == std::io::ErrorKind::PermissionDenied
                            || err.raw_os_error() == Some(30)
                        {
                            self.root_dir = None;
                        } else {
                            return Err(format!("write cache entry {} failed: {err}", path.display()));
                        }
                    }
                }
                Err(err) => {
                    if err.kind() == std::io::ErrorKind::PermissionDenied
                        || err.raw_os_error() == Some(30)
                    {
                        self.root_dir = None;
                    } else {
                        return Err(format!("create temp cache entry {} failed: {err}", tmp_path.display()));
                    }
                }
            }
        }
        self.memory_cache.insert(key, artifact);
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn sample_artifact(hash: &str) -> CachedArtifact {
        let nil_hash = hex::encode(Sha256::digest([0x01]));
        CachedArtifact {
            content_hash: hash.to_string(),
            module_name: "demo".to_string(),
            mod_hash: nil_hash,
            clvm_hex: "80".to_string(),
            puzzle_bytes: 1,
            verified_invariants: vec!["inv".to_string()],
            erased_guards: 0,
            compiled_json: None,
            hf2_bytes: None,
        }
    }

    #[test]
    fn open_resilient_falls_back_when_target_is_unwritable() {
        // `/dev/null/impossible-subdir` cannot be created on Unix (`ENOTDIR` / `EROFS` class),
        // exercising automatic fallback to `temp_dir()/blue-cache` or `in_memory()`.
        let mut store = IncrementalStore::open_resilient("/dev/null/blue-readonly-cache");
        let key = IncrementalStore::compute_key("blue-0.12.1", "mempool", b"ast");
        store.put(sample_artifact(&key)).expect("put succeeds via resilient fallback");
        assert!(store.get(&key).is_some());
    }

    #[test]
    fn in_memory_store_round_trips_artifacts() {
        let mut store = IncrementalStore::in_memory();
        let key = IncrementalStore::compute_key("blue-0.12.1", "size", b"ir");
        assert!(store.get(&key).is_none());
        store.put(sample_artifact(&key)).expect("in-memory put");
        assert_eq!(store.get(&key).unwrap().clvm_hex, "80");
    }
}
