#!/usr/bin/env bash
# lean/verify_all.sh: 4-gate verification for the Lean 4.37.0 companion library:
#   1. SHA-256 integrity check against SHA256SUMS.txt
#   2. Strict compilation via `lake build --wfail` (0 errors, 0 warnings)
#   3. Independent kernel check via `lake env leanchecker --fresh -v Audit`
#   4. Complete axiom and source-hygiene audit (strictly [propext, Classical.choice, Quot.sound])
set -euo pipefail

DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
cd "$DIR"

LAKE_BIN="${LAKE:-lake}"
command -v "$LAKE_BIN" >/dev/null 2>&1 || { echo "lake not found in PATH (set LAKE=...)." >&2; exit 1; }

export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-1}"
export OMP_NUM_THREADS="${OMP_NUM_THREADS:-1}"

echo "=== Gate 1: SHA-256 integrity check ==="
if command -v sha256sum >/dev/null 2>&1; then
  sha256sum -c SHA256SUMS.txt
elif command -v shasum >/dev/null 2>&1; then
  shasum -a 256 -c SHA256SUMS.txt
else
  echo "Neither sha256sum nor shasum found." >&2
  exit 1
fi

echo "=== Gate 2: Source hygiene check ==="
python3 -B - <<'PY'
import re, sys
files = ["UniversalTreeIdentity.lean", "EdgeScaleAndBackboneCore.lean", "Audit.lean"]
for path in files:
    raw = open(path, encoding="utf-8").read()
    first = raw.splitlines()[0] if raw.splitlines() else ""
    if first != "module":
        sys.exit(f"FAIL: {path} does not begin with 'module' on line 1.")
    # Strip block comments /- ... -/ (including docstrings) and line comments -- ...
    stripped = re.sub(r"/-.*?-/", "", raw, flags=re.S)
    stripped = re.sub(r"--[^\n]*", "", stripped)
    m = re.search(r"\b(sorry|admit|native_decide|unsafe)\b|^\s*axiom\b", stripped, flags=re.M)
    if m:
        sys.exit(f"FAIL: forbidden keyword '{m.group(0).strip()}' found in code of {path}.")
print("  PASS: 0 sorry/admit/native_decide/unsafe/custom axioms; all files start with 'module'.")
PY

echo "=== Gate 3: lake build --wfail ==="
"$LAKE_BIN" build --wfail

echo "=== Gate 4: lake env leanchecker --fresh -v Audit ==="
"$LAKE_BIN" env leanchecker --fresh -v Audit

echo "=== Gate 5: Axiom footprint audit ==="
OUT="$(mktemp)"
trap 'rm -f "$OUT"' EXIT
"$LAKE_BIN" env lean Audit.lean > "$OUT"
python3 -B - "$OUT" <<'PY'
import re, sys
text = open(sys.argv[1], encoding="utf-8").read()
allowed = {"propext", "Classical.choice", "Quot.sound"}
matches = re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", text, flags=re.S)
if len(matches) != 74:
    sys.exit(f"FAIL: expected 74 audited theorems, found {len(matches)}")
for decl, ax_str in matches:
    axs = {a.strip() for a in ax_str.split(",") if a.strip()}
    bad = axs - allowed
    if bad:
        sys.exit(f"FAIL: {decl} uses non-standard axioms: {sorted(bad)}")
print(f"  PASS: {len(matches)} / 74 public theorems depend strictly on [propext, Classical.choice, Quot.sound].")
PY
echo "ALL LEAN VERIFICATION GATES PASSED."
