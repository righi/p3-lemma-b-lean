/- M7: assembly of Lemma B in the internal setting (classes `Fin N`, local conditions `Q`). -/
import P3LemmaB.Tilt
import P3LemmaB.Distinct

open Finset

namespace P3LemmaB

namespace CoreAux

/-- The numeric step: `hcond` gives `h (e t / N)^t ≤ 2^{-(2Θ+2)}`. -/
lemma numeric {h t N : ℕ} (hh : 1 ≤ h) (ht : 2 ≤ t) (htN : t ≤ N) (Θ : ℝ)
    (hcond : 2 * Θ + 2 + Real.logb 2 h ≤ (t : ℝ) * Real.logb 2 ((N : ℝ) / (Real.exp 1 * t))) :
    (h : ℝ) * (Real.exp 1 * t / N) ^ t ≤ (2 : ℝ) ^ (-(2 * Θ + 2)) := by
  have hhpos : (0 : ℝ) < h := by exact_mod_cast hh
  have htpos : (0 : ℝ) < t := by exact_mod_cast (show 0 < t by omega)
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hq : (0 : ℝ) < Real.exp 1 * t / N := by positivity
  have hx : (0 : ℝ) < (h : ℝ) * (Real.exp 1 * t / N) ^ t := by positivity
  have hlog : Real.logb 2 ((h : ℝ) * (Real.exp 1 * t / N) ^ t) ≤ -(2 * Θ + 2) := by
    rw [Real.logb_mul hhpos.ne' (by positivity), Real.logb_pow]
    have : Real.logb 2 ((N : ℝ) / (Real.exp 1 * t)) = -Real.logb 2 (Real.exp 1 * t / N) := by
      rw [← Real.logb_inv, inv_div]
    rw [this] at hcond
    linarith
  calc (h : ℝ) * (Real.exp 1 * t / N) ^ t
      = (2 : ℝ) ^ Real.logb 2 ((h : ℝ) * (Real.exp 1 * t / N) ^ t) :=
        (Real.rpow_logb (by norm_num) (by norm_num) hx).symm
    _ ≤ (2 : ℝ) ^ (-(2 * Θ + 2)) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hlog

end CoreAux

open CoreAux in
/-- **Lemma B, internal form.** -/
theorem lemmaB_core {h k N t : ℕ} (hk : 2 ≤ k) (hkh : k ≤ h)
    (Q : (K : Finset (Fin h)) → (K → Fin N) → Bool) (Good : Finset (Fin h → Fin N))
    (hGood : Good ⊆ cset k Q) (hC : 0 < (cset k Q).card) (ht : 2 ≤ t) (htN : t ≤ N)
    (hcond : 2 * (h.choose k : ℝ) * (2 * (t : ℝ)) ^ k / sigmaC (cset k Q) + 2 + Real.logb 2 h
        ≤ (t : ℝ) * Real.logb 2 ((N : ℝ) / (Real.exp 1 * t))) :
    ∃ U : Fin h → Finset (Fin N), (∀ i, (U i).card = t) ∧ Fintype.piFinset U ⊆ cset k Q ∧
      ((Fintype.piFinset U \ Good).card : ℝ) ≤ 2 ^ (h + 1) * kappaC (cset k Q) Good * (t : ℝ) ^ h := by
  set C := cset k Q with hCdef
  have hh : 1 ≤ h := by omega
  have hN : 1 ≤ N := by omega
  have hG := split_cor (s := 2 * t) (by omega) hN Q Good hGood hC
  have hD := distinct_entries hh ht htN
  have hnum := numeric hh ht htN (Theta k (2 * t) C) (by
    have : 2 * Theta k (2 * t) C = 2 * (h.choose k : ℝ) * (2 * (t : ℝ)) ^ k / sigmaC C := by
      simp only [Theta]; push_cast; ring
    rw [this]; exact hcond)
  have hcardpos : (0 : ℝ) ≤ (Fintype.card (Lists h (2 * t) N) : ℝ) := by positivity
  have hlt : (shortEvent (h := h) (s := 2 * t) (N := N) t).card
      < (goodEvent (s := 2 * t) C Good).card := by
    have := mul_le_mul_of_nonneg_right hnum hcardpos
    exact_mod_cast (hD.trans_le this).trans_le hG
  obtain ⟨X, hXg, hXs⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  simp only [goodEvent, mem_filter, mem_univ, true_and] at hXg
  obtain ⟨hfull, hDcard⟩ := hXg
  simp only [shortEvent, mem_filter, mem_univ, true_and, not_exists, not_lt] at hXs
  have hU : ∀ i, ∃ V ⊆ univ.image (X i), V.card = t := fun i => exists_subset_card_eq (hXs i)
  choose U hUsub hUcard using hU
  have : Nonempty (Fin (2 * t)) := ⟨⟨0, by omega⟩⟩
  let a : (Fin h → Fin N) → Pos h (2 * t) := fun u i => Function.invFun (X i) (u i)
  have htup : ∀ u ∈ Fintype.piFinset U, tup X (a u) = u := by
    intro u hu
    funext i
    have hi := hUsub i (Fintype.mem_piFinset.mp hu i)
    obtain ⟨j, -, hj⟩ := mem_image.mp hi
    exact Function.invFun_eq ⟨j, hj⟩
  have hinC : ∀ u ∈ Fintype.piFinset U, u ∈ C := by
    intro u hu
    have : a u ∈ Sset C X := by rw [hfull]; exact mem_univ _
    simp only [Sset, mem_filter, mem_univ, true_and] at this
    rwa [htup u hu] at this
  refine ⟨U, hUcard, hinC, ?_⟩
  have hle : (Fintype.piFinset U \ Good).card ≤ (Dset C Good X).card := by
    refine card_le_card_of_injOn a ?_ ?_
    · intro u hu
      have hu' := mem_sdiff.mp hu
      simp only [Dset, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq]
      rw [htup u hu'.1]
      exact mem_sdiff.mpr ⟨hinC u hu'.1, hu'.2⟩
    · intro u hu v hv huv
      have hu' := (mem_sdiff.mp hu).1
      have hv' := (mem_sdiff.mp hv).1
      rw [← htup u hu', ← htup v hv']
      simp only [huv]
  calc ((Fintype.piFinset U \ Good).card : ℝ) ≤ (Dset C Good X).card := by exact_mod_cast hle
    _ ≤ 2 * kappaC C Good * ((2 * t : ℕ) : ℝ) ^ h := hDcard
    _ = 2 ^ (h + 1) * kappaC C Good * (t : ℝ) ^ h := by push_cast; rw [mul_pow, pow_succ]; ring

end P3LemmaB
