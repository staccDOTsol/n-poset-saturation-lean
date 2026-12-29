# Changelog

## 2026-12-29T15:29:31Z

- Summary: Add Line-1 GitHub Sponsors link to `README.md`, add `.github/FUNDING.yml` (`github: [staccDOTsol]`), and refresh `SHA256SUMS.txt`. No proof, code, data, or `LICENSE` files modified.
- Changed files: `README.md`, `.github/FUNDING.yml`, `CHANGELOG.md`, `SHA256SUMS.txt`.
- Metric delta: none (documentation and repository funding metadata only).
- Verification status: all proof/code/data SHA-256 checksums unchanged; `SHA256SUMS.txt` verified OK.

All notable changes to `n-poset-saturation-lean` are documented in this file.

## 2026-12-29 13:54Z - Initial release (`sat*(n, N) >= ceil((n + 6) / 2)`)

- **Summary:** Initial standalone zero-import Lean `4.37.1` formalization proving `n + |G| + 5 <= 2 * |F|` (hence `sat*(n, N) >= ceil((n + 6) / 2)` for all `n >= 3`, a 2.0x unconditional improvement over Ivan and Wang 2025, `arXiv:2511.08965v2`, `(n + 6) / 4`), plus the connected corollary `n + 3 <= |F|` and the exact order-embedding theorem `NPosetSat.isN_gives_embedding`.
- **Changed files:**
  - `NSatLower.lean` (3,621 lines, 177,138 bytes, SHA-256 `59019656a2855839ddcd9f7ee4e27d7cfc76816bb34f11a352808075ac4da3ac`)
  - `README.md`
  - `CHANGELOG.md`
  - `LICENSE` (MIT, Jarett Dunn)
  - `SHA256SUMS.txt`
- **Metric delta:** Lower bound on `sat*(n, N)` for `n >= 3` improved from `(n + 6) / 4` (`arXiv:2511.08965v2`) to `(n + 6) / 2` (2.0x factor); connected families improved to `n + 3`.
- **Verification status:** `LEAN_RC=0`, `0` errors, `0` warnings under `elan run leanprover/lean4:v4.37.1 lean -DautoImplicit=false`; `0` imports, `0` `sorry`, `0` `native_decide`; all 4 exported theorems depend strictly on `[propext, Classical.choice, Quot.sound]`.
