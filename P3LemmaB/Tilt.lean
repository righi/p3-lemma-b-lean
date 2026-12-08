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

/-- `Φ_λ > 0`: the all-constant list at a point of `C` is full. -/
lemma phi_pos {h s N : ℕ} (hN : 1 ≤ N) (C Good : Finset (Fin h → Fin N)) (hC : 0 < C.card)
    {lam : ℝ} (hl0 : 0 < lam) : 0 < Phi s C Good lam := by
  obtain ⟨hrho, -⟩ := sum_log_rho_ge (h := h) (s := s) hN C Good hl0
  obtain ⟨y, hy⟩ := Finset.card_pos.1 hC
  let X0 : Lists h s N := fun i _ => y i
  have hS0 : Sset C X0 = univ := by
    ext a
    simp only [Sset, mem_filter, mem_univ, true_and, iff_true]
    exact hy
  have := hrho X0
  rw [hS0] at this
  exact this

/-- From `log₂(1/x) ≤ T` to `2^{-T} ≤ x`. -/
lemma rpow_neg_le_of_logb {x T : ℝ} (hx : 0 < x) (hT : Real.logb 2 (1 / x) ≤ T) :
    (2 : ℝ) ^ (-T) ≤ x := by
  rw [one_div, Real.logb_inv] at hT
  calc (2 : ℝ) ^ (-T) ≤ 2 ^ (Real.logb 2 x) :=
        Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
    _ = x := Real.rpow_logb two_pos (by norm_num) hx

/-- **Lemma 3.5 (split)**, in counting form, with `b = 2κ s^h`. -/
lemma split_bound {h s N : ℕ} (hN : 1 ≤ N) (C Good : Finset (Fin h → Fin N)) {lam : ℝ}
    (hl0 : 0 < lam) (hl1 : lam ≤ 1) :
    (Fintype.card (Lists h s N) : ℝ) * Phi s C Good lam
      ≤ ((goodEvent (s := s) C Good).card : ℝ)
        + lam ^ (2 * kappaC C Good * (s : ℝ) ^ h)
          * ((univ.filter fun X : Lists h s N =>
              2 * kappaC C Good * (s : ℝ) ^ h < ((Dset C Good X).card : ℝ)).card : ℝ) := by
  classical
  set b := 2 * kappaC C Good * (s : ℝ) ^ h with hb
  have hM : (Fintype.card (Lists h s N) : ℝ) ≠ 0 := by
    exact_mod_cast (card_lists_pos (h := h) (s := s) hN).ne'
  rw [Phi, rho, avg, mul_div_cancel₀ _ hM]
  calc (∑ X : Lists h s N, ∏ a ∈ (univ : Finset (Pos h s)), wlam C Good lam (tup X a))
      ≤ ∑ X : Lists h s N, ((if Sset C X = univ ∧ ((Dset C Good X).card : ℝ) ≤ b then (1 : ℝ)
          else 0) + (if b < ((Dset C Good X).card : ℝ) then lam ^ b else 0)) := by
        refine Finset.sum_le_sum fun X _ => ?_
        by_cases hfull : Sset C X = univ
        · have hp : ∏ a ∈ (univ : Finset (Pos h s)), wlam C Good lam (tup X a)
              = lam ^ (Dset C Good X).card := by
            rw [← prod_wlam_Sset C Good lam X, hfull]
          rw [hp]
          by_cases hd : ((Dset C Good X).card : ℝ) ≤ b
          · rw [if_pos ⟨hfull, hd⟩, if_neg (not_lt.2 hd), add_zero]
            exact pow_le_one₀ hl0.le hl1
          · rw [if_neg (fun h => hd h.2), if_pos (lt_of_not_ge hd), zero_add, ← Real.rpow_natCast]
            exact Real.rpow_le_rpow_of_exponent_ge hl0 hl1 (le_of_not_ge hd)
        · obtain ⟨a, ha⟩ : ∃ a, a ∉ Sset C X := by
            by_contra hc
            push Not at hc
            exact hfull (eq_univ_of_forall hc)
          have h0 : ∏ a ∈ (univ : Finset (Pos h s)), wlam C Good lam (tup X a) = 0 := by
            refine Finset.prod_eq_zero (mem_univ a) ?_
            simp only [Sset, mem_filter, mem_univ, true_and] at ha
            simp [wlam, ha]
          rw [h0, if_neg (fun h => hfull h.1), zero_add]
          split_ifs
          · exact (Real.rpow_pos_of_pos hl0 _).le
          · exact le_refl _
    _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_boole, ← Finset.sum_filter, Finset.sum_const,
          nsmul_eq_mul, mul_comm]
        rfl

end TiltAux

open TiltAux in
/-- **Lemma 3.4 + 3.3 (tilted entropy bound).** `log(1/Φ_λ) ≤ Θ + μ log(1/λ)`, `μ = κ s^h`. -/
theorem tilted_bound {h k s N : ℕ} (hs : 1 ≤ s) (hN : 1 ≤ N)
    (Q : (K : Finset (Fin h)) → (K → Fin N) → Bool) (Good : Finset (Fin h → Fin N))
    (hGood : Good ⊆ cset k Q) (hC : 0 < (cset k Q).card) (lam : ℝ) (hl0 : 0 < lam) (hl1 : lam ≤ 1) :
    Real.logb 2 (1 / Phi s (cset k Q) Good lam)
      ≤ Theta k s (cset k Q) + kappaC (cset k Q) Good * (s : ℝ) ^ h * Real.logb 2 (1 / lam) := by
  classical
  set C := cset k Q with hCdef
  set M : ℝ := (Fintype.card (Lists h s N) : ℝ) with hMdef
  have : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
  have hMpos : 0 < M := by rw [hMdef]; exact_mod_cast card_lists_pos (h := h) (s := s) hN
  have hNh : (0 : ℝ) < (N : ℝ) ^ h := by
    have : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    positivity
  have hCpos : (0 : ℝ) < C.card := by exact_mod_cast hC
  have hσ : 0 < sigmaC C := div_pos hCpos hNh
  have hshpos : (0 : ℝ) < (s : ℝ) ^ h := by
    have : (0 : ℝ) < s := by exact_mod_cast (show 0 < s by omega)
    positivity
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  obtain ⟨hrho, hlow⟩ := sum_log_rho_ge (h := h) (s := s) hN C Good hl0
  have hΦ : 0 < Phi s C Good lam := phi_pos hN C Good hC hl0
  set Φ := Phi s C Good lam with hΦdef
  -- upper bound via the weighted Mubayi inequality
  have hup : ∀ X : Lists h s N, Real.log (rho (wlam C Good lam) (Sset C X))
      ≤ ((Sset C X).card : ℝ) / (s : ℝ) ^ h * Real.log Φ := by
    intro X
    have hm := weighted_mubayi hs hN (wlam C Good lam) (wlam_nonneg C Good hl0.le) (Sset C X)
    rw [← Real.log_rpow hΦ]
    exact Real.log_le_log (hrho X) hm
  have hSsum : (∑ X : Lists h s N, ((Sset C X).card : ℝ))
      = (s : ℝ) ^ h * ((C.card : ℝ) / (N : ℝ) ^ h) * M := sum_card_filter_tup hN C
  have hDsum : (∑ X : Lists h s N, ((Dset C Good X).card : ℝ))
      = (s : ℝ) ^ h * (((C \ Good).card : ℝ) / (N : ℝ) ^ h) * M := sum_card_filter_tup hN (C \ Good)
  have hA_le : (∑ X : Lists h s N, Real.log (rho (wlam C Good lam) (Sset C X)))
      ≤ Real.log Φ * sigmaC C * M := by
    calc _ ≤ ∑ X : Lists h s N, ((Sset C X).card : ℝ) / (s : ℝ) ^ h * Real.log Φ :=
          Finset.sum_le_sum fun X _ => hup X
      _ = (∑ X : Lists h s N, ((Sset C X).card : ℝ)) / (s : ℝ) ^ h * Real.log Φ := by
          rw [Finset.sum_div, Finset.sum_mul]
      _ = _ := by
          rw [hSsum, sigmaC]; field_simp
  -- the range of `S`
  have hRpos : (0 : ℝ) < ((univ.image fun X : Lists h s N => Sset C X).card : ℝ) := by
    exact_mod_cast Finset.card_pos.2 ⟨_, mem_image_of_mem _ (mem_univ (Classical.arbitrary _))⟩
  have hlogR : Real.log ((univ.image fun X : Lists h s N => Sset C X).card : ℝ)
      ≤ (h.choose k : ℝ) * (s : ℝ) ^ k * Real.log 2 := by
    calc _ ≤ Real.log ((2 : ℝ) ^ (h.choose k * s ^ k)) :=
          Real.log_le_log hRpos (by exact_mod_cast card_image_Sset_le (h := h) (k := k) (s := s) Q)
      _ = _ := by rw [Real.log_pow]; push_cast; ring
  have hκσ : kappaC C Good * sigmaC C = ((C \ Good).card : ℝ) / (N : ℝ) ^ h := by
    rw [kappaC, sigmaC]; field_simp
  rw [hDsum, ← hκσ, ← hMdef] at hlow
  have hMR := mul_le_mul_of_nonneg_left hlogR hMpos.le
  -- combine: σ M (-log Φ) ≤ M C(h,k) s^k log 2 - log λ s^h κ σ M
  have hcomb : sigmaC C * M * (-Real.log Φ)
      ≤ sigmaC C * M * ((h.choose k : ℝ) * (s : ℝ) ^ k * Real.log 2 / sigmaC C
          - kappaC C Good * (s : ℝ) ^ h * Real.log lam) := by
    have e : sigmaC C * M * ((h.choose k : ℝ) * (s : ℝ) ^ k * Real.log 2 / sigmaC C
          - kappaC C Good * (s : ℝ) ^ h * Real.log lam)
        = M * ((h.choose k : ℝ) * (s : ℝ) ^ k * Real.log 2)
          - Real.log lam * ((s : ℝ) ^ h * (kappaC C Good * sigmaC C) * M) := by
      field_simp
    rw [e]
    nlinarith
  have key := le_of_mul_le_mul_left hcomb (mul_pos hσ hMpos)
  rw [Real.logb, Real.logb, one_div, Real.log_inv, one_div, Real.log_inv, Theta]
  have e2 : (h.choose k : ℝ) * (s : ℝ) ^ k / sigmaC C
        + kappaC C Good * (s : ℝ) ^ h * (-Real.log lam / Real.log 2)
      = ((h.choose k : ℝ) * (s : ℝ) ^ k * Real.log 2 / sigmaC C
          - kappaC C Good * (s : ℝ) ^ h * Real.log lam) / Real.log 2 := by
    field_simp; ring
  rw [e2]
  exact div_le_div_of_nonneg_right key hlog2.le

open TiltAux in
/-- **Corollary 3.6.** `Pr[X full and |D(X)| ≤ 2κ s^h] ≥ 2^{-2Θ-2}`. -/
theorem split_cor {h k s N : ℕ} (hs : 1 ≤ s) (hN : 1 ≤ N)
    (Q : (K : Finset (Fin h)) → (K → Fin N) → Bool) (Good : Finset (Fin h → Fin N))
    (hGood : Good ⊆ cset k Q) (hC : 0 < (cset k Q).card) :
    (2 : ℝ) ^ (-(2 * Theta k s (cset k Q) + 2)) * (Fintype.card (Lists h s N) : ℝ)
      ≤ ((goodEvent (s := s) (cset k Q) Good).card : ℝ) := by
  classical
  set C := cset k Q with hCdef
  set M : ℝ := (Fintype.card (Lists h s N) : ℝ) with hMdef
  have hMpos : 0 < M := by rw [hMdef]; exact_mod_cast card_lists_pos (h := h) (s := s) hN
  have hNh : (0 : ℝ) < (N : ℝ) ^ h := by
    have : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    positivity
  have hCpos : (0 : ℝ) < C.card := by exact_mod_cast hC
  have hσ : 0 < sigmaC C := div_pos hCpos hNh
  have hshpos : (0 : ℝ) < (s : ℝ) ^ h := by
    have : (0 : ℝ) < s := by exact_mod_cast (show 0 < s by omega)
    positivity
  set Θ := Theta k s C with hΘdef
  have hΘ : 0 ≤ Θ := div_nonneg (by positivity) hσ.le
  have hκ0 : 0 ≤ kappaC C Good := div_nonneg (by positivity) hCpos.le
  rcases eq_or_lt_of_le hκ0 with hκ | hκ
  · -- κ = 0: `D ≡ ∅`, use `λ = 1`
    have hb := split_bound (s := s) hN C Good one_pos le_rfl
    have hbad : (univ.filter fun X : Lists h s N =>
        2 * kappaC C Good * (s : ℝ) ^ h < ((Dset C Good X).card : ℝ)) = ∅ := by
      have hCG : (C \ Good).card = 0 := by
        have h0 : ((C \ Good).card : ℝ) / C.card = 0 := hκ.symm
        rcases div_eq_zero_iff.1 h0 with h1 | h1
        · exact_mod_cast h1
        · exact absurd h1 hCpos.ne'
      rw [Finset.card_eq_zero] at hCG
      refine Finset.filter_false_of_mem fun X _ => ?_
      have hD : Dset C Good X = ∅ := by
        ext a; simp [Dset, hCG]
      rw [hD, ← hκ]; simp
    rw [hbad, Finset.card_empty, Nat.cast_zero, mul_zero, add_zero] at hb
    have ht := tilted_bound hs hN Q Good hGood hC 1 one_pos le_rfl
    rw [div_one, Real.logb_one, mul_zero, add_zero] at ht
    have hΦ := rpow_neg_le_of_logb (phi_pos hN C Good hC one_pos) ht
    have h2 : (2 : ℝ) ^ (-(2 * Θ + 2)) ≤ 2 ^ (-Θ) :=
      Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
    calc (2 : ℝ) ^ (-(2 * Θ + 2)) * M ≤ Phi s C Good 1 * M :=
          mul_le_mul_of_nonneg_right (h2.trans hΦ) hMpos.le
      _ ≤ _ := by rw [mul_comm]; exact hb
  · -- κ > 0: `λ = 2^{-(Θ+1)/μ}`, `b = 2μ`
    set μ := kappaC C Good * (s : ℝ) ^ h with hμdef
    have hμ : 0 < μ := mul_pos hκ hshpos
    set lam : ℝ := (2 : ℝ) ^ (-(Θ + 1) / μ) with hlamdef
    have hl0 : 0 < lam := Real.rpow_pos_of_pos two_pos _
    have hl1 : lam ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos one_le_two
        (div_nonpos_of_nonpos_of_nonneg (by linarith) hμ.le)
    have hlogb : Real.logb 2 (1 / lam) = (Θ + 1) / μ := by
      rw [one_div, Real.logb_inv, hlamdef, Real.logb_rpow two_pos (by norm_num)]; ring
    have ht := tilted_bound hs hN Q Good hGood hC lam hl0 hl1
    rw [hlogb] at ht
    have ht' : Real.logb 2 (1 / Phi s C Good lam) ≤ 2 * Θ + 1 := by
      have e : Θ + μ * ((Θ + 1) / μ) = 2 * Θ + 1 := by field_simp; ring
      rw [← e]; exact ht
    have hΦ := rpow_neg_le_of_logb (phi_pos hN C Good hC hl0) ht'
    have hb := split_bound (s := s) hN C Good hl0 hl1
    have hlamb : lam ^ (2 * kappaC C Good * (s : ℝ) ^ h) = (2 : ℝ) ^ (-(2 * Θ + 2)) := by
      rw [hlamdef, ← Real.rpow_mul two_pos.le]
      congr 1
      rw [show 2 * kappaC C Good * (s : ℝ) ^ h = 2 * μ by rw [hμdef]; ring]
      field_simp
    rw [hlamb] at hb
    have hbad : ((univ.filter fun X : Lists h s N =>
        2 * kappaC C Good * (s : ℝ) ^ h < ((Dset C Good X).card : ℝ)).card : ℝ) ≤ M := by
      rw [hMdef]; exact_mod_cast Finset.card_le_univ _
    have h2 : (2 : ℝ) ^ (-(2 * Θ + 1)) = 2 * 2 ^ (-(2 * Θ + 2)) := by
      rw [show -(2 * Θ + 1) = 1 + -(2 * Θ + 2) by ring, Real.rpow_add two_pos, Real.rpow_one]
    have hpos : 0 ≤ (2 : ℝ) ^ (-(2 * Θ + 2)) := (Real.rpow_pos_of_pos two_pos _).le
    have h3 := mul_le_mul_of_nonneg_left hΦ hMpos.le
    have h4 := mul_le_mul_of_nonneg_left hbad hpos
    rw [h2] at h3
    nlinarith

end P3LemmaB
