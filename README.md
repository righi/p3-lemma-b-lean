# p3-lemma-b-lean

A Lean 4 formalization of **Lemma B** (the robust hypergraph blow-up lemma) and **Corollary 2.1** from

> Michael Amor Righi, *A robust hypergraph blow-up lemma and almost homogeneous sets in non-universal hypergraphs*,
> version 1.0, 7 December 2026. Preprint, not peer reviewed. Zenodo, [doi:10.5281/zenodo.24956644](https://doi.org/10.5281/zenodo.24956644).

## What is formalized

| Paper | Lean |
|---|---|
| Lemma B (§2) | `P3LemmaB.lemmaB : P3LemmaB.LemmaBStatement` |
| Lemma B with the hypothesis that P is h-partite | `P3LemmaB.lemmaB_partite` |
| Corollary 2.1 (§2), including N₀ and the explicit t | `P3LemmaB.corollary21 : P3LemmaB.Corollary21Statement` |

`P3LemmaB/Statement.lean` states both results in the paper's own setting: disjoint parts V₁,…,V_h of size N in an arbitrary type, the clique set C(P), σ, κ, condition (2.1) with base-2 logarithms, and the bound 2^{h+1}κt^h. It uses nothing from the proof files. `lemmaB` drops the paper's hypothesis that P is h-partite, because the proof does not use it, so `lemmaB` is slightly stronger than the published lemma. `lemmaB_partite` is the published statement verbatim.

`CORRESPONDENCE.md` maps each manuscript statement and proof step to its Lean counterpart and lists where the Lean proof argues differently. The main difference is that the paper's entropy argument (Lemmas 3.3–3.4) is replaced by an entropy-free support-size bound plus Jensen's inequality.

**Not formalized:** Lemma A_r, the hypergraph regularity and counting lemmas, and the main theorem on the Amir–Shapira–Tyomkyn conjecture. This repository does **not** claim a formal verification of the paper's main theorem.

## Related formalizations
As of 8 December 2026 we know of no other formalization of Mubayi's quantitative blow-up theorem (arXiv:2611.33108), of a robust version such as Lemma B, or of the Amir–Shapira–Tyomkyn conjecture. Erdős's 1964 theorem on complete r-partite subhypergraphs (the hypergraph Kővári–Sós–Turán bound) and the qualitative K_h(M) theorem are formalized in Lean in [google-deepmind/formal-papers](https://github.com/google-deepmind/formal-papers): see `PaperLib/Combinatorics/ExtremalGraphTheory/PartiteBoxTuran.lean`. Those files do not give blow-ups of size (log N)^{1/(k−1)}, and they have no defect version. This repository does not depend on them.

## Trusted base
- The Lean kernel and Mathlib.
- The three standard axioms `propext`, `Classical.choice` and `Quot.sound`.
- No `sorry`, no custom axioms, no `native_decide`, no computation.

`audit/Axioms.lean` prints the axioms of the main theorems.

## Pinned versions
- Lean `leanprover/lean4:v4.37.0-rc1` (`lean-toolchain`)
- Mathlib `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`; all transitive dependencies are pinned in `lake-manifest.json`

## Build and verify
Requires [elan](https://github.com/leanprover/elan).
```
lake exe cache get      # download prebuilt Mathlib for the pinned commit
scripts/audit.sh        # scan for forbidden constructs, lake build, axiom check (9 theorems)
```
For a clean-room check from a fresh clone, run `scripts/cleanroom.sh /path/to/empty/dir [repo-url-or-path]`.

## How it was produced
The formalization was written by AI agents (Claude, Anthropic) under the author's direction. It went through two independent AI reviews: one of the statements against the paper, and a final review of the whole development. The Lean kernel checks the proofs. The statements in `Statement.lean` and their correspondence with the paper are what a reader needs to check, and an independent human expert review is still outstanding.

## Citation
See `CITATION.cff`. Please cite the paper (doi:10.5281/zenodo.24956644) when using this formalization.

## License
- Lean code, Lake configuration and scripts: Apache License 2.0 (`LICENSE`).
- Prose documentation (`README.md`, `CORRESPONDENCE.md`): CC BY 4.0 (`LICENSE-docs`).
- Mathlib and its dependencies are not included in this repository. They are fetched at build time under their own licenses (Mathlib: Apache 2.0).
