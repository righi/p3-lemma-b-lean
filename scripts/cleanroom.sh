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
python3 -c 'import json;print("mathlib rev", [p["rev"] for p in json.load(open("lake-manifest.json"))["packages"] if p["name"]=="mathlib"][0])'
lake exe cache get
scripts/audit.sh
