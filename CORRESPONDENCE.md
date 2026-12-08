# Theorem-to-manuscript correspondence

Manuscript: M. A. Righi, *A robust hypergraph blow-up lemma and almost homogeneous sets in non-universal hypergraphs*, v1.0 (7 December 2026), doi:10.5281/zenodo.24956644. Section numbers refer to that version.
Pins: Lean v4.37.0-rc1; Mathlib 31ce06eaadf4a200c0e1407c5f10953cf606b8f8.
Trusted base: Lean kernel, Mathlib, `propext`, `Classical.choice`, `Quot.sound` (see `scripts/audit.sh`).

## 1. Published statements (paper §2) → `P3LemmaB/Statement.lean`, `P3LemmaB/Main.lean`

| Manuscript | Lean | Notes |
|---|---|---|
| Notation: log = log₂, e | `Real.logb 2`, `Real.exp 1` | |
| Disjoint V₁,…,V_h, \|V_i\| = N | `V : Fin h → Finset α`, `hV : ∀ i, (V i).card = N`, `Pairwise (Disjoint on V)` | α is an arbitrary type in any universe (`Type u`) |
| h-partite k-graph P | `P : Finset (Finset α)`; `IsPartiteGraph V k P` | Partiteness is **not needed**. `lemmaB` omits it, which makes it stronger; `lemmaB_partite` is the version with the hypothesis |
| transversal h-tuple y ∈ V₁×⋯×V_h | `y : Fin h → α` with `y ∈ Fintype.piFinset V` | |
| C(P) | `cliqueSet V k P` = tuples with `powersetCard k (univ.image y) ⊆ P` | "every k-subset of {y₁,…,y_h} lies in P" |
| σ = \|C(P)\|/N^h | `sigma V k P N` | |
| κ = \|C(P)∖Good\|/\|C(P)\| | `kappa V k P Good` | |
| Lemma B: hypotheses h ≥ k ≥ 2, σ > 0, Good ⊆ C(P), 2 ≤ t ≤ N, (2.1) | arguments of `LemmaBStatement` | (2.1) is written literally: `2*C(h,k)*(2t)^k/σ + 2 + logb 2 h ≤ t * logb 2 (N/(e*t))` |
| Lemma B: conclusion | `Conclusion V k P Good t`: ∃ U, U i ⊆ V i, \|U i\| = t, piFinset U ⊆ C(P), \|piFinset U ∖ Good\| ≤ 2^(h+1)·κ·t^h | |
| **Lemma B** | `theorem P3LemmaB.lemmaB : LemmaBStatement` (also `lemmaB_partite`) | |
| t of Corollary 2.1 | `corT h k σ₀ N` = ⌊(σ₀·log₂N/(2^(k+4)·C(h,k)))^(1/(k−1))⌋ | real subtraction k−1; nat floor of a nonnegative real |
| **Corollary 2.1** (∀ h ≥ k ≥ 2, σ₀ ∈ (0,1] ∃ N₀ …) | `theorem P3LemmaB.corollary21 : Corollary21Statement` | N₀ depends only on (h, k, σ₀); the proof does not use σ₀ ≤ 1 |

The statements were reviewed independently twice before release (a statement-faithfulness review, then a final review of the whole development). Neither found a blocking issue.

## 2. Proof (paper §3) → internal files

The internal setting (`Defs.lean`) has every class equal to `Fin N`. The clique set is `cset k Q`, the tuples satisfying local conditions `Q K` on each k-set K of classes; this is the generality of Remark 3.8(a). `Transfer.lean` shows `cliqueSet V k P = (cset k Qloc).map Φ` and that σ and κ are unchanged. Probabilities and expectations are uniform averages and counts over finite types; no measure theory is used.

| Manuscript | Lean | Deviation from the published proof |
|---|---|---|
| §3.1: lists 𝒳, x_a, S(X), D(X), ρ_w, w_λ, Φ_λ, Θ | `Lists`, `tup`, `Sset`, `Dset`, `rho`, `wlam`, `Phi`, `Theta` | — |
| eq. (3.1): E\|S\| = σs^h, E\|D\| = κσs^h | `TiltAux.sum_card_filter_tup` (with `card_tup_fibre_eq`, `card_tup_mem_mul`) | uniformity of x_a is proved by translation in `Fin N` |
| Lemma 3.1 (Hölder/AM–GM) | `holder_amgm` | none (weighted AM–GM with weights 1/s) |
| Lemma 3.2 (weighted Mubayi), copying step (3.2) | `Mubayi.copy` (power form ρ(J)^s ≤ ∏_u ρ(S_{i,u}J)), via `avg_update`, `E1`, `E2` | Averages over a fresh copy of list i instead of conditioning on the other lists; the same independence argument |
| Lemma 3.2, iteration | `Mubayi.iter`, `weighted_mubayi` | Integer powers ρ(J)^{s^h} ≤ ρ([s]^h)^{\|J\|}, by induction over the set of classes already treated; converted to the rpow form once at the end. J = ∅ uses x^0 = 1 |
| Φ_λ > 0 | `TiltAux.phi_pos` | Obtained from the lower bound at the constant list, not from the explicit N^{-hs}λ^{s^h} |
| Lemma 3.3 (H(S) ≤ C(h,k)s^k) | `TiltAux.card_image_Sset_le`: \|range S\| ≤ 2^{C(h,k)s^k} | No Shannon entropy; the support-size bound is used directly |
| Lemma 3.4 (tilted bound) | `TiltAux.sum_log_rho_ge`, `tilted_bound` | The conditional Jensen step for z ↦ λ^z and the bound H ≤ log\|supp\| are merged into one Jensen inequality for the concave log. This gives E log ρ(S) ≥ −log\|supp S\| − log(1/λ)·E\|D\|, which is weaker than the paper's −H(S) form but enough for the outer inequality of Lemma 3.4, log(1/Φ_λ) ≤ Θ + μ log(1/λ). That outer inequality is what `tilted_bound` states, and it is the only part used later |
| Lemma 3.5 (split) | `TiltAux.split_bound` | Counting form M·Φ_λ ≤ \|good\| + λ^b·#{\|D\| > b} |
| Corollary 3.6 | `split_cor` | none: κ = 0 with λ = 1, κ > 0 with λ = 2^{−(Θ+1)/μ} |
| Lemma 3.7 (distinct entries) | `distinct_entries` (with `DistinctAux.piece`, `short_sub`, `key`) | Same union bound; the final strict inequality uses a simpler chain (C(N,r) ≤ N^r/r!, r^r ≤ e^r r!, r^{r+2} < N(r+1)^{r+1}) |
| Proof of Lemma B | `CoreAux.numeric`, `lemmaB_core` | none (positions chosen via `Function.invFun`; injectivity gives the defect count) |
| Proof of Corollary 2.1 | `Cor.exists_N0`, `Cor.eventually_sqrt_bound`, `Cor.corollary21_of_lemmaB` | N₀ comes from the eventual conditions log₂N ≥ max(1, 2^m/c, (4/3)(2+log₂h)) and e(1 + c·log₂N) ≤ √N, equivalent in effect to the paper's t ≤ √N/e and N ≥ (4h)^{4/3} |

No step of the published proof was found to be wrong or to have a gap. All deviations are alternative proofs of the same intermediate statements.

## 3. Out of scope
Lemma A_r, the Rödl–Schacht regularity and counting lemmas, Lemma CL, and Theorem 1 itself are not formalized.
