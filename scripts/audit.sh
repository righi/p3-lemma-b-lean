#!/usr/bin/env bash
# Build the library, scan for forbidden constructs, and check axioms of the main theorems.
set -euo pipefail
cd "$(dirname "$0")/.."
echo "== forbidden-construct scan"
if grep -rnE '\bsorry\b|\badmit\b|^\s*axiom\b|native_decide|implemented_by|@\[extern|\bunsafe\b' P3LemmaB P3LemmaB.lean; then
  echo "FAIL: forbidden construct found"; exit 1; fi
echo "none"
echo "== lake build"
lake build 2>&1 | grep -E "error|warning: .*sorry|Build completed" || true
echo "== axioms"
out=$(lake env lean audit/Axioms.lean 2>&1)
echo "$out"
bad=$(echo "$out" | grep "depends on axioms" | grep -v "depends on axioms: \[propext, Classical.choice, Quot.sound\]" || true)
n=$(echo "$out" | grep -c "depends on axioms: \[propext, Classical.choice, Quot.sound\]" || true)
if [ -n "$bad" ] || [ "$n" -ne 8 ]; then echo "FAIL: axiom audit"; exit 1; fi
echo "PASS: 8/8 theorems use only the standard axioms"
