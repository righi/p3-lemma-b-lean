/- Transfer to the paper's setting, Lemma B, Corollary 2.1. -/
import P3LemmaB.Statement
import P3LemmaB.Core
import P3LemmaB.Transfer

open Finset

universe u

namespace P3LemmaB

/-- **Lemma B** (paper §2), in the paper's setting. -/
theorem lemmaB : LemmaBStatement.{u} := Transfer.lemmaB_of_core

/-- **Corollary 2.1** (paper §2). -/
theorem corollary21 : Corollary21Statement.{u} := Cor.corollary21_of_lemmaB lemmaB

/-- Lemma B with the paper's hypothesis that `P` is an `h`-partite `k`-graph (`lemmaB` does not
need it, so this is a direct specialisation, recorded for the correspondence document). -/
theorem lemmaB_partite {α : Type u} [DecidableEq α] (h k N t : ℕ) (V : Fin h → Finset α)
    (P : Finset (Finset α)) (Good : Finset (Fin h → α)) (hk : 2 ≤ k) (hkh : k ≤ h)
    (hV : ∀ i, (V i).card = N) (hdisj : Pairwise (fun i j => Disjoint (V i) (V j)))
    (_hP : IsPartiteGraph V k P) (hσ : 0 < sigma V k P N) (hGood : Good ⊆ cliqueSet V k P)
    (ht : 2 ≤ t) (htN : t ≤ N)
    (hcond : 2 * (h.choose k : ℝ) * (2 * (t : ℝ)) ^ k / sigma V k P N + 2 + Real.logb 2 h
        ≤ (t : ℝ) * Real.logb 2 ((N : ℝ) / (Real.exp 1 * t))) :
    Conclusion V k P Good t :=
  lemmaB h k N t V P Good hk hkh hV hdisj hσ hGood ht htN hcond

end P3LemmaB
