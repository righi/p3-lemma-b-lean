/- M6: Lemma 3.7 (distinct entries). -/
import P3LemmaB.Defs

open Finset

namespace P3LemmaB

/-- **Lemma 3.7.** With `s = 2t`, `Pr[some list has ≤ t−1 distinct entries] < h (e t / N)^t`. -/
theorem distinct_entries {h t N : ℕ} (hh : 1 ≤ h) (ht : 2 ≤ t) (htN : t ≤ N) :
    ((shortEvent (h := h) (s := 2 * t) (N := N) t).card : ℝ)
      < (h : ℝ) * (Real.exp 1 * t / N) ^ t * (Fintype.card (Lists h (2 * t) N) : ℝ) := by
  sorry

end P3LemmaB
