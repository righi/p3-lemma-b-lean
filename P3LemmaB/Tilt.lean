/- M3–M5: Lemma 3.3 (entropy of S, entropy-free form), Lemma 3.4 (tilted bound),
Lemma 3.5 (split) and Corollary 3.6. -/
import P3LemmaB.Mubayi

open Finset

namespace P3LemmaB

namespace TiltAux

/-! ### Counting facts about the uniform list space -/

/-- All fibres of `X ↦ x_a` have the same size (translation invariance). -/
lemma card_tup_fibre_eq {h s N : ℕ} (hN : 1 ≤ N) (a : Pos h s) (y y' : Fin h → Fin N) :
    (univ.filter fun X : Lists h s N => tup X a = y).card =
    (univ.filter fun X : Lists h s N => tup X a = y').card := by
  have : NeZero N := ⟨by omega⟩
  let c : Lists h s N := fun i _ => y' i - y i
  refine Finset.card_bij (fun X _ => X + c) ?_ ?_ ?_
  · intro X hX
    simp only [mem_filter, mem_univ, true_and] at hX ⊢
    funext i
    have := congrFun hX i
    simp only [tup, Pi.add_apply, c] at this ⊢
    rw [this]; abel
  · intro X₁ _ X₂ _ hX
    simpa using hX
  · intro X' hX'
    refine ⟨X' - c, ?_, by simp⟩
    simp only [mem_filter, mem_univ, true_and] at hX' ⊢
    funext i
    have := congrFun hX' i
    simp only [tup, Pi.sub_apply, c] at this ⊢
    rw [this]; abel

/-- `Pr[x_a ∈ T] = |T| / N^h`, in counting form. -/
lemma card_tup_mem_mul {h s N : ℕ} (hN : 1 ≤ N) (a : Pos h s) (T : Finset (Fin h → Fin N)) :
    (univ.filter fun X : Lists h s N => tup X a ∈ T).card * N ^ h
      = T.card * Fintype.card (Lists h s N) := by
  set y0 : Fin h → Fin N := fun _ => ⟨0, by omega⟩
  set f0 := (univ.filter fun X : Lists h s N => tup X a = y0).card
  have h1 : (univ.filter fun X : Lists h s N => tup X a ∈ T).card = T.card * f0 := by
    rw [card_eq_sum_card_fiberwise (f := fun X : Lists h s N => tup X a) (t := T)]
    · rw [Finset.card_eq_sum_ones T, Finset.sum_mul, one_mul]
      refine Finset.sum_congr rfl fun y hy => ?_
      rw [Finset.filter_filter]
      refine Eq.trans ?_ (card_tup_fibre_eq hN a y y0)
      congr 1
      refine Finset.filter_congr fun X _ => ?_
      constructor
      · rintro ⟨_, h2⟩; exact h2
      · intro h2; exact ⟨h2 ▸ hy, h2⟩
    · intro X hX
      simpa using hX
  have h2 : Fintype.card (Lists h s N) = N ^ h * f0 := by
    rw [← Finset.card_univ, card_eq_sum_card_fiberwise (f := fun X : Lists h s N => tup X a)
      (t := univ) (fun _ _ => mem_coe.2 (mem_univ _))]
    rw [Finset.sum_congr rfl fun y _ => card_tup_fibre_eq hN a y y0]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
      smul_eq_mul]
  rw [h1, h2]; ring

/-- `E Σ_a 1{x_a ∈ T} = s^h |T| / N^h`, in counting form. -/
lemma sum_card_filter_tup {h s N : ℕ} (hN : 1 ≤ N) (T : Finset (Fin h → Fin N)) :
    (∑ X : Lists h s N, ((univ.filter fun a : Pos h s => tup X a ∈ T).card : ℝ))
      = (s : ℝ) ^ h * ((T.card : ℝ) / (N : ℝ) ^ h) * (Fintype.card (Lists h s N) : ℝ) := by
  have hNh : (N : ℝ) ^ h ≠ 0 := pow_ne_zero _ (by exact_mod_cast (show N ≠ 0 by omega))
  have hswap : (∑ X : Lists h s N, ((univ.filter fun a : Pos h s => tup X a ∈ T).card : ℝ))
      = ∑ a : Pos h s, ((univ.filter fun X : Lists h s N => tup X a ∈ T).card : ℝ) := by
    simp only [Finset.natCast_card_filter]
    exact Finset.sum_comm
  rw [hswap]
  have : ∀ a : Pos h s, ((univ.filter fun X : Lists h s N => tup X a ∈ T).card : ℝ)
      = (T.card : ℝ) / (N : ℝ) ^ h * (Fintype.card (Lists h s N) : ℝ) := by
    intro a
    rw [div_mul_eq_mul_div, eq_div_iff hNh]
    exact_mod_cast card_tup_mem_mul hN a T
  rw [Finset.sum_congr rfl fun a _ => this a, Finset.sum_const, Finset.card_univ,
    Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul]
  push_cast; ring

/-! ### Lemma 3.3: the range of `S` is small -/

/-- `|range S| ≤ 2^{C(h,k) s^k}` (replaces `H(S(X)) ≤ C(h,k) s^k`). -/
lemma card_image_Sset_le {h k s N : ℕ} (Q : (K : Finset (Fin h)) → (K → Fin N) → Bool) :
    (univ.image fun X : Lists h s N => Sset (cset k Q) X).card ≤ 2 ^ (h.choose k * s ^ k) := by
  classical
  let E : Lists h s N → ((K : powersetCard k (univ : Finset (Fin h))) → (K.1 → Fin s) → Bool) :=
    fun X K b => Q K.1 (fun i => X i (b i))
  let F : ((K : powersetCard k (univ : Finset (Fin h))) → (K.1 → Fin s) → Bool) →
      Finset (Pos h s) :=
    fun e => univ.filter fun a => ∀ K, e K (fun i => a i) = true
  have hSF : ∀ X, Sset (cset k Q) X = F (E X) := by
    intro X
    ext a
    simp [Sset, cset, F, E, tup]
  have himg : (univ.image fun X : Lists h s N => Sset (cset k Q) X) = (univ.image E).image F := by
    rw [Finset.image_image]
    exact Finset.image_congr fun X _ => hSF X
  rw [himg]
  refine (Finset.card_image_le).trans ((Finset.card_le_univ _).trans (le_of_eq ?_))
  rw [Fintype.card_pi]
  have : ∀ K : powersetCard k (univ : Finset (Fin h)),
      Fintype.card ((K.1 → Fin s) → Bool) = 2 ^ (s ^ k) := by
    intro K
    have hK : K.1.card = k := (mem_powersetCard.1 K.2).2
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_coe, hK]
  rw [Finset.prod_congr rfl fun K _ => this K, Finset.prod_const, Finset.card_univ,
    Fintype.card_coe, card_powersetCard, Finset.card_univ, Fintype.card_fin, ← pow_mul, mul_comm]

/-! ### Weights -/

lemma wlam_nonneg {h N : ℕ} (C Good : Finset (Fin h → Fin N)) {lam : ℝ} (hl0 : 0 ≤ lam)
    (y : Fin h → Fin N) : 0 ≤ wlam C Good lam y := by
  unfold wlam; split_ifs <;> first | exact le_refl _ | exact zero_le_one | exact hl0

/-- On `S(X)` the weight product is `λ^{|D(X)|}`. -/
lemma prod_wlam_Sset {h s N : ℕ} (C Good : Finset (Fin h → Fin N)) (lam : ℝ) (X : Lists h s N) :
    ∏ a ∈ Sset C X, wlam C Good lam (tup X a) = lam ^ (Dset C Good X).card := by
  classical
  have h1 : ∀ a ∈ Sset C X, wlam C Good lam (tup X a) = if a ∈ Dset C Good X then lam else 1 := by
    intro a ha
    simp only [Sset, mem_filter, mem_univ, true_and] at ha
    simp [wlam, Dset, ha, mem_sdiff]
  rw [Finset.prod_congr rfl h1, Finset.prod_ite_mem, Finset.prod_const]
  congr 1
  congr 1
  ext a
  simp [Sset, Dset, mem_sdiff]

lemma card_lists_pos {h s N : ℕ} (hN : 1 ≤ N) : 0 < Fintype.card (Lists h s N) := by
  rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]
  positivity

/-- `M ρ_w(S(X)) ≥ Σ_{X' : S(X') = S(X)} λ^{|D(X')|}`. -/
lemma fibre_sum_le_rho {h s N : ℕ} (hN : 1 ≤ N) (C Good : Finset (Fin h → Fin N)) {lam : ℝ}
    (hl0 : 0 ≤ lam) (J : Finset (Pos h s)) :
    (∑ X' ∈ univ.filter (fun X' : Lists h s N => Sset C X' = J), lam ^ (Dset C Good X').card)
      ≤ (Fintype.card (Lists h s N) : ℝ) * rho (wlam C Good lam) J := by
  have hM : (Fintype.card (Lists h s N) : ℝ) ≠ 0 := by
    exact_mod_cast (card_lists_pos (h := h) (s := s) hN).ne'
  rw [rho, avg, mul_div_cancel₀ _ hM]
  calc (∑ X' ∈ univ.filter (fun X' : Lists h s N => Sset C X' = J), lam ^ (Dset C Good X').card)
      = ∑ X' ∈ univ.filter (fun X' : Lists h s N => Sset C X' = J),
          ∏ a ∈ J, wlam C Good lam (tup X' a) := by
        refine Finset.sum_congr rfl fun X' hX' => ?_
        simp only [mem_filter, mem_univ, true_and] at hX'
        rw [← hX', prod_wlam_Sset]
    _ ≤ ∑ X' : Lists h s N, ∏ a ∈ J, wlam C Good lam (tup X' a) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun X' _ _ =>
          Finset.prod_nonneg fun a _ => wlam_nonneg C Good hl0 _

/-! ### Lemma 3.4: the tilted bound -/

/-- Lower bound for `Σ_X log ρ_w(S(X))` (Jensen + Gibbs, entropy-free form). -/
lemma sum_log_rho_ge {h s N : ℕ} (hN : 1 ≤ N) (C Good : Finset (Fin h → Fin N)) {lam : ℝ}
    (hl0 : 0 < lam) :
    (∀ X : Lists h s N, 0 < rho (wlam C Good lam) (Sset C X)) ∧
    Real.log lam * (∑ X : Lists h s N, ((Dset C Good X).card : ℝ))
      - (Fintype.card (Lists h s N) : ℝ) *
          Real.log ((univ.image fun X : Lists h s N => Sset C X).card : ℝ)
      ≤ ∑ X : Lists h s N, Real.log (rho (wlam C Good lam) (Sset C X)) := by
  classical
  set M : ℝ := (Fintype.card (Lists h s N) : ℝ) with hMdef
  have : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
  have hMpos : 0 < M := by rw [hMdef]; exact_mod_cast card_lists_pos (h := h) (s := s) hN
  set R := univ.image fun X : Lists h s N => Sset C X
  let G : Finset (Pos h s) → ℝ := fun J =>
    ∑ X' ∈ univ.filter (fun X' : Lists h s N => Sset C X' = J), lam ^ (Dset C Good X').card
  have hGpos : ∀ X : Lists h s N, 0 < G (Sset C X) := by
    intro X
    refine Finset.sum_pos' (fun X' _ => by positivity) ⟨X, by simp, by positivity⟩
  have hGle : ∀ X : Lists h s N, G (Sset C X) ≤ M * rho (wlam C Good lam) (Sset C X) :=
    fun X => fibre_sum_le_rho hN C Good hl0.le _
  have hrho : ∀ X : Lists h s N, 0 < rho (wlam C Good lam) (Sset C X) := by
    intro X
    have := (hGpos X).trans_le (hGle X)
    exact pos_of_mul_pos_right this hMpos.le
  refine ⟨hrho, ?_⟩
  let z : Lists h s N → ℝ := fun X => lam ^ (Dset C Good X).card / rho (wlam C Good lam) (Sset C X)
  have hz : ∀ X, 0 < z X := fun X => div_pos (by positivity) (hrho X)
  -- Σ_X λ^{d(X)} / G(S X) = |R|
  have hsumG : (∑ X : Lists h s N, lam ^ (Dset C Good X).card / G (Sset C X)) = (R.card : ℝ) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun X : Lists h s N => Sset C X) (t := R)
      (fun X _ => mem_image_of_mem _ (mem_univ X))]
    rw [Finset.card_eq_sum_ones, Nat.cast_sum]
    refine Finset.sum_congr rfl fun J hJ => ?_
    obtain ⟨X0, -, hX0⟩ := mem_image.1 hJ
    have hGJ : 0 < G J := hX0 ▸ hGpos X0
    rw [Finset.sum_congr rfl fun X hX => by
      rw [(mem_filter.1 hX).2]]
    rw [← Finset.sum_div, Nat.cast_one]
    exact div_self hGJ.ne'
  have hsumz : (∑ X : Lists h s N, (1 / M) • z X) ≤ (R.card : ℝ) := by
    rw [← hsumG]
    refine Finset.sum_le_sum fun X _ => ?_
    have e : (1 / M) • z X = lam ^ (Dset C Good X).card / (M * rho (wlam C Good lam) (Sset C X)) := by
      have := hMpos.ne'; have := (hrho X).ne'
      simp only [smul_eq_mul, z]; field_simp
    rw [e]
    exact div_le_div_of_nonneg_left (by positivity) (hGpos X) (hGle X)
  have hjensen := (strictConcaveOn_log_Ioi.concaveOn).le_map_sum
    (t := (univ : Finset (Lists h s N))) (w := fun _ => 1 / M) (p := z)
    (fun _ _ => by positivity)
    (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← hMdef]; field_simp)
    (fun X _ => Set.mem_Ioi.2 (hz X))
  have hRpos : (0 : ℝ) < R.card := by
    exact_mod_cast Finset.card_pos.2 ⟨_, mem_image_of_mem _ (mem_univ (Classical.arbitrary _))⟩
  have h2 : (∑ X : Lists h s N, (1 / M) • Real.log (z X)) ≤ Real.log (R.card : ℝ) :=
    hjensen.trans (Real.log_le_log (Finset.sum_pos (fun X _ => by
      have := hz X; positivity) ⟨Classical.arbitrary _, mem_univ _⟩) hsumz)
  have hlogz : ∀ X, Real.log (z X)
      = ((Dset C Good X).card : ℝ) * Real.log lam - Real.log (rho (wlam C Good lam) (Sset C X)) := by
    intro X
    rw [Real.log_div (by positivity) (hrho X).ne', Real.log_pow]
  simp only [smul_eq_mul, hlogz, ← Finset.mul_sum, Finset.sum_sub_distrib] at h2
  rw [← Finset.sum_mul] at h2
  rw [one_div, inv_mul_le_iff₀ hMpos] at h2
  linarith

end TiltAux

open TiltAux in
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
