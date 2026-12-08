# p3-lemma-b-lean (PRIVATE)

Lean 4 formalization of **Lemma B** (robust blow-up lemma) and **Corollary 2.1** of

> M. A. Righi, *Almost-homogeneous hypergraphs*, v1.0, 7 December 2026, Zenodo, doi:10.5281/zenodo.24956644.

The work is tracked in mathgenius#24. The repository is private, and neither publication nor a public claim is authorised.

## Main theorems
- `P3LemmaB.lemmaB : LemmaBStatement`
- `P3LemmaB.corollary21 : Corollary21Statement`

The statements are in `P3LemmaB/Statement.lean`, in the paper's own setting. See `CORRESPONDENCE.md` for the mapping between Lean and the manuscript.

## Pins
- Lean `leanprover/lean4:v4.37.0-rc1` (`lean-toolchain`)
- Mathlib `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`; all transitive pins are in `lake-manifest.json`

## Build and check
```
lake exe cache get      # prebuilt Mathlib for the pinned commit
scripts/audit.sh        # forbidden-construct scan, lake build, #print axioms (must be the 3 standard axioms)
```
Clean-room run, from a fresh clone: `scripts/cleanroom.sh /path/to/empty/dir`.

**Trusted base:** the Lean kernel, Mathlib, and `propext`, `Classical.choice`, `Quot.sound`. The proof uses no `native_decide` and no computation.

## License
Apache-2.0 (code).
