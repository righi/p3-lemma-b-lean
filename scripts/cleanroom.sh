#!/usr/bin/env bash
# Clean-room verification: fresh clone of the committed tree, fresh Mathlib from the pinned
# commit (prebuilt oleans via `lake exe cache get`), full build, axiom audit.
# Usage: scripts/cleanroom.sh <empty-work-dir> [git-url-or-path]
set -euo pipefail
work=${1:?work dir}; src=${2:-$(cd "$(dirname "$0")/.." && pwd)}
mkdir -p "$work"; cd "$work"
git clone -q "$src" p3; cd p3
git log -1 --format='commit %H'
cat lean-toolchain
grep -A1 '"url": "https://github.com/leanprover-community/mathlib4"' lake-manifest.json | head -2
grep '"rev"' lake-manifest.json | head -1
lake exe cache get
scripts/audit.sh
