#!/usr/bin/env bash
# Build the library, scan for forbidden constructs, and check axioms of the main theorems.
set -euo pipefail
cd "$(dirname "$0")/.."
echo "== forbidden-construct scan"
if grep -rnE '\bsorry\b|\badmit\b|^\s*(private |protected )?axiom\b|\bopaque\b|native_decide|implemented_by|@\[extern|\bunsafe\b' P3LemmaB P3LemmaB.lean; then
  echo "FAIL: forbidden construct found"; exit 1; fi
if grep -rnE '^\s*set_option' P3LemmaB P3LemmaB.lean | grep -vE 'set_option linter\.'; then
  echo "FAIL: non-linter set_option found"; exit 1; fi
echo "none"
echo "== lake build"
mkdir -p .lake
lake build 2>&1 | tee .lake/audit-build.log | grep -E "error|Build completed"
if grep -q "declaration uses 'sorry'" .lake/audit-build.log; then echo "FAIL: sorry in build"; exit 1; fi
echo "== axioms"
out=$(lake env lean audit/Axioms.lean 2>&1)
echo "$out"
bad=$(echo "$out" | grep "depends on axioms" | grep -v "depends on axioms: \[propext, Classical.choice, Quot.sound\]" || true)
n=$(echo "$out" | grep -c "depends on axioms: \[propext, Classical.choice, Quot.sound\]" || true)
if [ -n "$bad" ] || [ "$n" -ne 9 ]; then echo "FAIL: axiom audit"; exit 1; fi
echo "PASS: 9/9 theorems use only the standard axioms"
