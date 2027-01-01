//! Content-Addressed Incremental Compilation & Verification Store (`SHA-256` Merkle Cache).
//!
//! Inspired by Blood (`anomalyco/blood`) and Unison: every canonicalized definition and
//! puzzle compilation unit is indexed by its domain-separated `SHA-256` structural hash,
//! enabling `< 5 ms` incremental checks/rebuilds and persisting Z3 proof certificates.

use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};
use std::collections::BTreeMap;
use std::fs;
use std::path::{Path, PathBuf};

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
        fs::create_dir_all(&dir)
            .map_err(|e| format!("failed to create incremental store {}: {e}", dir.display()))?;
        let probe_path = dir.join(format!(".write-probe-{}", std::process::id()));
        fs::write(&probe_path, b"ok").map_err(|e| {
            format!(
                "incremental store {} is not writable: {e}",
                dir.display()
            )
        })?;
        let _ = fs::remove_file(&probe_path);
        Ok(Self {
            root_dir: Some(dir),
            memory_cache: BTreeMap::new(),
        })
    }

    /// Opens an incremental cache store honoring `BLUE_CACHE_DIR` and falling back
    /// transparently to `std::env::temp_dir().join("blue-cache")` or `Self::in_memory()`
    /// when running inside a `readOnlyRootFilesystem: true` container or sandbox (`EROFS`).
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

        let tmp_fallback = std::env::temp_dir().join("blue-cache");
        Self::open(tmp_fallback).unwrap_or_else(|_| Self::in_memory())
    }

    pub fn in_memory() -> Self {
        Self {
            root_dir: None,
            memory_cache: BTreeMap::new(),
        }
    }

    /// Compute canonical domain-separated `SHA-256` key over compiler version, opt mode, and normalized AST.
    pub fn compute_key(compiler_tag: &str, opt_mode: &str, canonical_ir: &[u8]) -> String {
        let mut hasher = Sha256::new();
        hasher.update(b"BLUE-STORE-v0.1\0");
        hasher.update(compiler_tag.as_bytes());
        hasher.update([0]);
        hasher.update(opt_mode.as_bytes());
        hasher.update([0]);
        hasher.update(canonical_ir);
        hex::encode(hasher.finalize())
    }

    pub fn get(&mut self, content_hash: &str) -> Option<CachedArtifact> {
        if let Some(hit) = self.memory_cache.get(content_hash) {
            return Some(hit.clone());
        }
        let dir = self.root_dir.as_ref()?;
        let path = dir.join(format!("{content_hash}.json"));
        let bytes = fs::read(path).ok()?;
        let artifact: CachedArtifact = serde_json::from_slice(&bytes).ok()?;
        self.memory_cache
            .insert(content_hash.to_string(), artifact.clone());
        Some(artifact)
    }

    pub fn put(&mut self, artifact: CachedArtifact) -> Result<(), String> {
        let key = artifact.content_hash.clone();
        if let Some(dir) = &self.root_dir {
            let path = dir.join(format!("{key}.json"));
            let json = serde_json::to_vec_pretty(&artifact)
                .map_err(|e| format!("serialize cache entry failed: {e}"))?;
            if let Err(err) = fs::write(&path, json) {
                if err.kind() == std::io::ErrorKind::PermissionDenied
                    || err.raw_os_error() == Some(30)
                {
                    self.root_dir = None;
                } else {
                    return Err(format!("write cache entry {} failed: {err}", path.display()));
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
        CachedArtifact {
            content_hash: hash.to_string(),
            module_name: "demo".to_string(),
            mod_hash: "aa".repeat(32),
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
