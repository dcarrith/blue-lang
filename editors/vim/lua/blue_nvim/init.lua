-- Native Neovim (0.10 / 0.11+) LSP, Auto-Suggestions, Semantic Highlighting & Format-on-Save for Blue (proven.blue)
local M = {}

function M.setup(opts)
  opts = opts or {}
  local cmd = opts.cmd or { "blue-lsp" }
  local format_on_save = opts.format_on_save ~= false

  vim.filetype.add({
    extension = {
      blue = "blue",
    },
  })

  local root_markers = { "Blue.toml", "Cargo.toml", ".blue-cache", ".git" }

  -- Neovim 0.11+ native vim.lsp.config support
  if vim.lsp and vim.lsp.config then
    vim.lsp.config.blue_lsp = {
      cmd = cmd,
      filetypes = { "blue" },
      root_markers = root_markers,
    }
    vim.lsp.enable("blue_lsp")
  end

  -- Fallback FileType autocmd for Neovim 0.9 / 0.10 without nvim-lspconfig
  local group = vim.api.nvim_create_augroup("ProvenBlueLsp", { clear = true })
  vim.api.nvim_create_autocmd("FileType", {
    group = group,
    pattern = "blue",
    callback = function(ev)
      if not (vim.lsp and vim.lsp.config) and vim.fn.executable(cmd[1]) == 1 then
        local root = vim.fs.dirname(vim.fs.find(root_markers, { upward = true })[1] or vim.api.nvim_buf_get_name(ev.buf))
        vim.lsp.start({
          name = "blue-lsp",
          cmd = cmd,
          root_dir = root,
        })
      end

      if format_on_save then
        vim.api.nvim_create_autocmd("BufWritePre", {
          group = group,
          buffer = ev.buf,
          callback = function()
            vim.lsp.buf.format({ bufnr = ev.buf, timeout_ms = 1500 })
          end,
        })
      end
    end,
  })
end

return M
