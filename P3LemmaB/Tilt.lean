/- M3–M5: Lemma 3.3 (entropy of S, entropy-free form), Lemma 3.4 (tilted bound),
Lemma 3.5 (split) and Corollary 3.6. -/
import P3LemmaB.Mubayi

open Finset

namespace P3LemmaB

/-- **Lemma 3.4 + 3.3 (tilted entropy bound).** `log(1/Φ_λ) ≤ Θ + μ log(1/λ)`, `μ = κ s^h`. -/
theorem tilted_bound {h k s N : ℕ} (hs : 1 ≤ s) (hN : 1 ≤ N)
    (Q : (K : Finset (Fin h)) → (K → Fin N) → Bool) (Good : Finset (Fin h → Fin N))
    (hGood : Good ⊆ cset k Q) (hC : 0 < (cset k Q).card) (lam : ℝ) (hl0 : 0 < lam) (hl1 : lam ≤ 1) :
    Real.logb 2 (1 / Phi s (cset k Q) Good lam)
      ≤ Theta k s (cset k Q) + kappaC (cset k Q) Good * (s : ℝ) ^ h * Real.logb 2 (1 / lam) := by
  sorry

/-- **Corollary 3.6.** `Pr[X full and |D(X)| ≤ 2κ s^h] ≥ 2^{-2Θ-2}`. -/
theorem split_cor {h k s N : ℕ} (hs : 1 ≤ s) (hN : 1 ≤ N)
    (Q : (K : Finset (Fin h)) → (K → Fin N) → Bool) (Good : Finset (Fin h → Fin N))
    (hGood : Good ⊆ cset k Q) (hC : 0 < (cset k Q).card) :
    (2 : ℝ) ^ (-(2 * Theta k s (cset k Q) + 2)) * (Fintype.card (Lists h s N) : ℝ)
      ≤ ((goodEvent (s := s) (cset k Q) Good).card : ℝ) := by
  sorry

end P3LemmaB
