#!/usr/bin/env bash
# verify_all.sh: one-command deterministic verification of the stdlib Python 3
# exact finite-N verifier, YAML citation metadata, and temporary-directory
# LaTeX build of paper/paper.tex.
set -euo pipefail

usage() {
  cat <<'EOF'
Usage: ./verify_all.sh [--python-only | --with-lean | --help]

Runs the verification pipeline:
  1. Zero-dependency Python 3 verifier (scripts/verify_sparse_is.py)
     executed under `python3 -B -W error`.
  2. YAML validation of CITATION.cff and lean/formalization.yaml
     (if ruby or PyYAML is installed), plus SHA-256 verification of lean/SHA256SUMS.txt.
  3. Temporary-directory LaTeX compilation of paper/paper.tex with zero-error
     and zero-warning verification (if tectonic or pdflatex is installed).
  4. Optional Lean 4.37.0 companion verification (`lean/verify_all.sh`), run when
     `--with-lean` is passed.

Options:
  --python-only   Run Python verifier, YAML validation, and Lean checksum check; skip LaTeX and Lean build.
  --with-lean     Also run the full Lean 4.37.0 build, leanchecker, and axiom audit in lean/.
  --help, -h      Show this help message.
EOF
}

RUN_LATEX=1
RUN_LEAN=0

while [[ $# -gt 0 ]]; do
  case "$1" in
    --python-only)
      RUN_LATEX=0
      RUN_LEAN=0
      ;;
    --with-lean)
      RUN_LEAN=1
      ;;
    -h|--help)
      usage
      exit 0
      ;;
    *)
      echo "Unknown option: $1" >&2
      usage >&2
      exit 2
      ;;
  esac
  shift
done

DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"

if [[ -n "${PYTHON:-}" ]]; then
  PY="$PYTHON"
else
  PY=""
  for cand in /opt/homebrew/bin/python3.12 python3.12 python3.11 python3.10 python3; do
    if command -v "$cand" >/dev/null 2>&1; then
      PY="$cand"
      break
    fi
  done
fi

command -v "$PY" >/dev/null 2>&1 || { echo "Python 3 not found. Python 3 is required." >&2; exit 1; }

unset PYTHONOPTIMIZE
export PYTHONDONTWRITEBYTECODE=1
START_TS=$SECONDS
OUT="$(mktemp -d)"
trap 'rm -rf "$OUT"' EXIT
SKIPPED=0

echo "=== Deterministic Python verifier and metadata checks ($PY)"
if "$PY" -B -W error "$DIR/scripts/verify_sparse_is.py" >"$OUT/verify.out" 2>"$OUT/verify.err"; then
  cat "$OUT/verify.out"
  echo "  PASS: scripts/verify_sparse_is.py"
else
  echo "  FAIL: scripts/verify_sparse_is.py" >&2
  cat "$OUT/verify.out" "$OUT/verify.err" >&2
  exit 1
fi

if command -v ruby >/dev/null 2>&1; then
  ruby -ryaml -e 'YAML.safe_load(File.read(ARGV[0]))' "$DIR/CITATION.cff"
  echo "  PASS: CITATION.cff parsed (ruby YAML)"
  if [[ -f "$DIR/lean/formalization.yaml" ]]; then
    ruby -ryaml -e 'YAML.safe_load(File.read(ARGV[0]))' "$DIR/lean/formalization.yaml"
    echo "  PASS: lean/formalization.yaml parsed (ruby YAML)"
  fi
elif "$PY" -B -c 'import yaml' 2>/dev/null; then
  "$PY" -B -c 'import sys, yaml; yaml.safe_load(open(sys.argv[1]))' "$DIR/CITATION.cff"
  echo "  PASS: CITATION.cff parsed (PyYAML)"
  if [[ -f "$DIR/lean/formalization.yaml" ]]; then
    "$PY" -B -c 'import sys, yaml; yaml.safe_load(open(sys.argv[1]))' "$DIR/lean/formalization.yaml"
    echo "  PASS: lean/formalization.yaml parsed (PyYAML)"
  fi
else
  echo "  SKIP: neither ruby nor PyYAML found for YAML validation"
  SKIPPED=1
fi

if [[ -f "$DIR/lean/SHA256SUMS.txt" ]]; then
  if command -v sha256sum >/dev/null 2>&1; then
    (cd "$DIR/lean" && sha256sum -c SHA256SUMS.txt >/dev/null)
    echo "  PASS: lean/SHA256SUMS.txt verified (sha256sum)"
  elif command -v shasum >/dev/null 2>&1; then
    (cd "$DIR/lean" && shasum -a 256 -c SHA256SUMS.txt >/dev/null)
    echo "  PASS: lean/SHA256SUMS.txt verified (shasum)"
  else
    echo "  SKIP: neither sha256sum nor shasum found for Lean checksum verification"
    SKIPPED=1
  fi
fi

if [[ "$RUN_LEAN" -eq 1 ]]; then
  echo "=== Lean 4.37.0 companion verification"
  bash "$DIR/lean/verify_all.sh"
fi

if [[ "$RUN_LATEX" -eq 1 ]]; then
  mkdir -p "$OUT/tex"
  cp "$DIR/paper/paper.tex" "$OUT/tex/paper.tex"
  if command -v tectonic >/dev/null 2>&1; then
    (
      cd "$OUT/tex"
      tectonic -X compile paper.tex --keep-logs >"$OUT/tex.out" 2>"$OUT/tex.err"
      test -s paper.pdf
      if grep -iE "warning|overfull|underfull|undefined|error" paper.log | grep -v "infwarerr" >/dev/null 2>&1; then
        echo "  FAIL: paper/paper.tex produced LaTeX warnings or bad boxes" >&2
        grep -iE "warning|overfull|underfull|undefined|error" paper.log | grep -v "infwarerr" >&2
        exit 1
      fi
    )
    echo "  PASS: paper/paper.tex temp-dir build (tectonic, 0 warnings)"
  elif command -v pdflatex >/dev/null 2>&1; then
    (
      cd "$OUT/tex"
      pdflatex -interaction=nonstopmode -halt-on-error paper.tex >/dev/null
      pdflatex -interaction=nonstopmode -halt-on-error paper.tex >/dev/null
      pdflatex -interaction=nonstopmode -halt-on-error paper.tex >/dev/null
      test -s paper.pdf
      if grep -iE "warning|overfull|underfull|undefined|error" paper.log | grep -v "infwarerr" >/dev/null 2>&1; then
        echo "  FAIL: paper/paper.tex produced LaTeX warnings or bad boxes" >&2
        grep -iE "warning|overfull|underfull|undefined|error" paper.log | grep -v "infwarerr" >&2
        exit 1
      fi
    )
    echo "  PASS: paper/paper.tex temp-dir build (pdflatex, 3 passes, 0 warnings)"
  else
    echo "  SKIP: neither tectonic nor pdflatex found; skipped temp-dir LaTeX build"
    SKIPPED=1
  fi
fi

ELAPSED=$((SECONDS - START_TS))
echo
echo "Result"
if [[ "$SKIPPED" -eq 0 ]]; then
  echo "  PASS (${ELAPSED}s)"
  echo "EVERYTHING PASSED."
else
  echo "  PARTIAL (core checks passed; optional tool skipped, ${ELAPSED}s)"
fi
