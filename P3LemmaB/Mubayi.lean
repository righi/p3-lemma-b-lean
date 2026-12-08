/- M1 + M2: Lemma 3.1 (Hölder/AM–GM) and Lemma 3.2 (weighted Mubayi inequality). -/
import P3LemmaB.Defs

open Finset

namespace P3LemmaB

/-- **Lemma 3.1.** `avg ∏_u g_u ≤ ∏_u (avg g_u^s)^{1/s}`. -/
theorem holder_amgm {Y : Type*} [Fintype Y] [Nonempty Y] (s : ℕ) (hs : 1 ≤ s)
    (g : Fin s → Y → ℝ) (hg : ∀ u y, 0 ≤ g u y) :
    avg (fun y => ∏ u, g u y) ≤ ∏ u, (avg fun y => g u y ^ s) ^ ((1 : ℝ) / s) := by
  sorry

/-- **Lemma 3.2 (weighted Mubayi inequality).** `ρ_w(J) ≤ ρ_w([s]^h)^{|J|/s^h}`
(Lean's `x ^ (0:ℝ) = 1` gives the paper's `J = ∅` convention). -/
theorem weighted_mubayi {h s N : ℕ} (hs : 1 ≤ s) (hN : 1 ≤ N)
    (w : (Fin h → Fin N) → ℝ) (hw : ∀ y, 0 ≤ w y) (J : Finset (Pos h s)) :
    rho w J ≤ rho w (univ : Finset (Pos h s)) ^ ((J.card : ℝ) / (s : ℝ) ^ h) := by
  sorry

end P3LemmaB
