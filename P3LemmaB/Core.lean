/- M7: assembly of Lemma B in the internal setting (classes `Fin N`, local conditions `Q`). -/
import P3LemmaB.Tilt
import P3LemmaB.Distinct

open Finset

namespace P3LemmaB

/-- **Lemma B, internal form.** -/
theorem lemmaB_core {h k N t : ℕ} (hk : 2 ≤ k) (hkh : k ≤ h)
    (Q : (K : Finset (Fin h)) → (K → Fin N) → Bool) (Good : Finset (Fin h → Fin N))
    (hGood : Good ⊆ cset k Q) (hC : 0 < (cset k Q).card) (ht : 2 ≤ t) (htN : t ≤ N)
    (hcond : 2 * (h.choose k : ℝ) * (2 * (t : ℝ)) ^ k / sigmaC (cset k Q) + 2 + Real.logb 2 h
        ≤ (t : ℝ) * Real.logb 2 ((N : ℝ) / (Real.exp 1 * t))) :
    ∃ U : Fin h → Finset (Fin N), (∀ i, (U i).card = t) ∧ Fintype.piFinset U ⊆ cset k Q ∧
      ((Fintype.piFinset U \ Good).card : ℝ) ≤ 2 ^ (h + 1) * kappaC (cset k Q) Good * (t : ℝ) ^ h := by
  sorry

end P3LemmaB
