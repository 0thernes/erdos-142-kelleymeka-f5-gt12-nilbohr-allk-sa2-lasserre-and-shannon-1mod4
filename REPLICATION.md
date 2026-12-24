# Clean-Machine Replication Guide (`REPLICATION.md`)

**Author:** Alexander Stephen Donahue (ORCID `0009-0006-8168-9648`)
**Toolchain:** `leanprover/lean4:v4.36.0` (zero Mathlib, zero external Lake dependencies)

## 1. Install Lean 4.36.0 via `elan`

```bash
curl https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh -sSf | sh -s -- -y --default-toolchain none
export PATH="$HOME/.elan/bin:$PATH"
```

When invoked inside this repository, `elan` reads `lean-toolchain` (`leanprover/lean4:v4.36.0`)
automatically.

## 2. Build & Fresh Kernel Verification (`0 sorry`, `0 native_decide`, `0 Mathlib`)

```bash
lake build Wave8Apex Challenge Solution VerifyAxioms
lake env leanchecker --fresh Wave8Apex
lake env leanchecker --fresh Solution
```

## 3. Audit `#print axioms` Parity with `README.md`

```bash
lake env lean VerifyAxioms.lean > /tmp/verify_axioms_live.txt
diff -u audit_artifacts/verify_axioms_output.txt /tmp/verify_axioms_live.txt
python3 scripts/check_readme_axioms.py
```

Every one of the 91 audited declarations must depend strictly on standard Lean 4 kernel axioms
within `[propext, Classical.choice, Quot.sound]`, with zero `sorryAx`, zero `Lean.ofReduceBool`,
and zero `Lean.trustCompiler`.

## 4. Run Independent AST Zero-Float Python Oracle & Live Negative Kernel Tamper Test

```bash
python3 scripts/verify_wave8_apex.py
```

This script verifies its own AST for zero floating-point operations, scans all 11 Lean source
files for forbidden escape hatches, independently recomputes exact witnesses across all five
pillars, and invokes `lake env lean` on a deliberately false theorem to confirm the active
kernel rejects tampered claims with non-zero exit code.

## 5. Verify SHA-256 Checksums & RFC 3161 Timestamp

```bash
sha256sum -c CHECKSUMS.sha256
# Optional: inspect DigiCert RFC 3161 timestamp token
openssl ts -reply -in CHECKSUMS.sha256.tsr -text
```

## 6. Clean-Room Compilation of the arXiv LaTeX Monograph

```bash
mkdir -p /tmp/wave8_arxiv && tar -xzf dist/arxiv_submission.tar.gz -C /tmp/wave8_arxiv
cd /tmp/wave8_arxiv
tectonic -X compile main.tex
```
