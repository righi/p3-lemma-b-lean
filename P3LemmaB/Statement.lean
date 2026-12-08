/-
Statements of Lemma B and Corollary 2.1 of
M. A. Righi, "A robust hypergraph blow-up lemma and almost homogeneous sets in non-universal hypergraphs", v1.0 (doi:10.5281/zenodo.24956644), Section 2.

This file contains ONLY definitions and the two statements as `Prop`s, so that they can be
checked against the paper on their own. The proofs live elsewhere and close `lemmaB` / `corollary21` in `Main.lean`.

Conventions (paper, "Notation"): `log` is base 2 (`Real.logb 2`), `e = Real.exp 1`.
-/
import Mathlib

open Finset

universe u

namespace P3LemmaB

variable {α : Type*} [DecidableEq α]

/-- `C(P)`: the transversal `h`-tuples `y ∈ V₁ × ⋯ × V_h` such that every `k`-subset of the
vertex set `{y₁, …, y_h}` lies in `P` (i.e. `powersetCard k {y₁,…,y_h} ⊆ P`). Tuples are functions `y : Fin h → α` with `y i ∈ V i`. -/
def cliqueSet {h : ℕ} (V : Fin h → Finset α) (k : ℕ) (P : Finset (Finset α)) :
    Finset (Fin h → α) :=
  (Fintype.piFinset V).filter fun y => (univ.image y).powersetCard k ⊆ P

/-- `P` is an `h`-partite `k`-graph on `(V₁,…,V_h)`: a set of `k`-sets meeting each `V i` in at
most one vertex. (Recorded for faithfulness; the formal Lemma B does not need it.) -/
def IsPartiteGraph {h : ℕ} (V : Fin h → Finset α) (k : ℕ) (P : Finset (Finset α)) : Prop :=
  ∀ e ∈ P, e.card = k ∧ ∀ i, (e ∩ V i).card ≤ 1

/-- `σ = |C(P)| / N^h`. -/
noncomputable def sigma {h : ℕ} (V : Fin h → Finset α) (k : ℕ) (P : Finset (Finset α)) (N : ℕ) : ℝ :=
  ((cliqueSet V k P).card : ℝ) / (N : ℝ) ^ h

/-- `κ = |C(P) ∖ Good| / |C(P)|`. -/
noncomputable def kappa {h : ℕ} (V : Fin h → Finset α) (k : ℕ) (P : Finset (Finset α))
    (Good : Finset (Fin h → α)) : ℝ :=
  ((cliqueSet V k P \ Good).card : ℝ) / ((cliqueSet V k P).card : ℝ)

/-- The conclusion of Lemma B for given data and given `t`: there are `U i ⊆ V i`, `|U i| = t`,
with `U₁ × ⋯ × U_h ⊆ C(P)` and `|(U₁ × ⋯ × U_h) ∖ Good| ≤ 2^(h+1) κ t^h`. -/
def Conclusion {h : ℕ} (V : Fin h → Finset α) (k : ℕ) (P : Finset (Finset α))
    (Good : Finset (Fin h → α)) (t : ℕ) : Prop :=
  ∃ U : Fin h → Finset α,
    (∀ i, U i ⊆ V i ∧ (U i).card = t) ∧
    Fintype.piFinset U ⊆ cliqueSet V k P ∧
    (((Fintype.piFinset U) \ Good).card : ℝ) ≤ 2 ^ (h + 1) * kappa V k P Good * (t : ℝ) ^ h

/-- **Lemma B (robust blow-up lemma).** `h ≥ k ≥ 2`; `V₁,…,V_h` pairwise disjoint of size `N`;
`P` an `h`-partite `k`-graph (any family of finite sets is allowed: the partiteness hypothesis is
not needed); `σ > 0`; `Good ⊆ C(P)` arbitrary; `t` an integer with `2 ≤ t ≤ N` and
  `2·C(h,k)·(2t)^k/σ + 2 + log h ≤ t·log(N/(e t))`  (2.1), logs base 2. -/
def LemmaBStatement : Prop :=
  ∀ {α : Type u} [DecidableEq α] (h k N t : ℕ) (V : Fin h → Finset α) (P : Finset (Finset α))
    (Good : Finset (Fin h → α)),
    2 ≤ k → k ≤ h →
    (∀ i, (V i).card = N) → Pairwise (fun i j => Disjoint (V i) (V j)) →
    0 < sigma V k P N →
    Good ⊆ cliqueSet V k P →
    2 ≤ t → t ≤ N →
    2 * (h.choose k : ℝ) * (2 * (t : ℝ)) ^ k / sigma V k P N + 2 + Real.logb 2 h
        ≤ (t : ℝ) * Real.logb 2 ((N : ℝ) / (Real.exp 1 * t)) →
    Conclusion V k P Good t

/-- The `t` of Corollary 2.1: `t = ⌊(σ₀ log N / (2^(k+4) C(h,k)))^(1/(k-1))⌋`. -/
noncomputable def corT (h k : ℕ) (σ₀ : ℝ) (N : ℕ) : ℕ :=
  ⌊(σ₀ * Real.logb 2 N / (2 ^ (k + 4) * (h.choose k : ℝ))) ^ ((1 : ℝ) / ((k : ℝ) - 1))⌋₊

/-- **Corollary 2.1.** For all `h ≥ k ≥ 2` and `σ₀ ∈ (0,1]` there is `N₀` such that the conclusion
of Lemma B holds whenever `N ≥ N₀`, `σ ≥ σ₀` and `t = corT h k σ₀ N`. -/
def Corollary21Statement : Prop :=
  ∀ (h k : ℕ) (σ₀ : ℝ), 2 ≤ k → k ≤ h → 0 < σ₀ → σ₀ ≤ 1 →
    ∃ N₀ : ℕ, ∀ {α : Type u} [DecidableEq α] (N : ℕ) (V : Fin h → Finset α) (P : Finset (Finset α))
      (Good : Finset (Fin h → α)),
      N₀ ≤ N →
      (∀ i, (V i).card = N) → Pairwise (fun i j => Disjoint (V i) (V j)) →
      σ₀ ≤ sigma V k P N →
      Good ⊆ cliqueSet V k P →
      Conclusion V k P Good (corT h k σ₀ N)

end P3LemmaB
