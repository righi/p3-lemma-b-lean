/- M1 + M2: Lemma 3.1 (Hölder/AM–GM) and Lemma 3.2 (weighted Mubayi inequality). -/
import P3LemmaB.Defs

open Finset

namespace P3LemmaB

namespace Mubayi

variable {ι : Type*} [Fintype ι]

lemma avg_nonneg {f : ι → ℝ} (hf : ∀ i, 0 ≤ f i) : 0 ≤ avg f := by
  unfold avg; exact div_nonneg (sum_nonneg fun i _ => hf i) (Nat.cast_nonneg _)

lemma avg_le_avg {f g : ι → ℝ} (hfg : ∀ i, f i ≤ g i) : avg f ≤ avg g := by
  unfold avg; exact div_le_div_of_nonneg_right (sum_le_sum fun i _ => hfg i) (Nat.cast_nonneg _)

lemma avg_const [Nonempty ι] (c : ℝ) : avg (fun _ : ι => c) = c := by
  unfold avg
  have : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp [card_univ]

lemma avg_sum {κ : Type*} (t : Finset κ) (f : κ → ι → ℝ) :
    avg (fun y => ∑ u ∈ t, f u y) = ∑ u ∈ t, avg (f u) := by
  unfold avg; rw [sum_comm, sum_div]

lemma avg_mul_left (c : ℝ) (f : ι → ℝ) : avg (fun y => c * f y) = c * avg f := by
  unfold avg; rw [← mul_sum, mul_div_assoc]

lemma avg_pi {κ α : Type*} [Fintype κ] [DecidableEq κ] [Fintype α] (f : κ → α → ℝ) :
    avg (fun z : κ → α => ∏ c, f c (z c)) = ∏ c, avg (f c) := by
  unfold avg
  rw [prod_div_distrib, ← Fintype.prod_sum, prod_const, card_univ, Fintype.card_fun]
  push_cast; rfl

/-- `(x, z) ↦ (update x i z, x i)` is a bijection. -/
def updEquiv {κ β : Type*} [DecidableEq κ] (i : κ) : (κ → β) × β ≃ (κ → β) × β where
  toFun p := (Function.update p.1 i p.2, p.1 i)
  invFun p := (Function.update p.1 i p.2, p.1 i)
  left_inv p := by simp
  right_inv p := by simp

/-- Averaging trick: resampling one coordinate does not change the average. -/
lemma avg_update {κ β : Type*} [Fintype κ] [DecidableEq κ] [Fintype β] [Nonempty β]
    (i : κ) (F : (κ → β) → ℝ) :
    avg F = avg (fun X => avg (fun z => F (Function.update X i z))) := by
  unfold avg
  have hc : (Fintype.card β : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [← sum_div, div_left_inj₀ (by exact_mod_cast Fintype.card_ne_zero)]
  have h1 := Fintype.sum_equiv (updEquiv (β := β) i) (fun p => F (Function.update p.1 i p.2))
    (fun q => F q.1) (fun _ => rfl)
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at h1
  simp only [sum_const, card_univ, nsmul_eq_mul] at h1
  show _ = (∑ X, ∑ z, F (Function.update X i z)) / _
  rw [h1, ← mul_sum]; field_simp

end Mubayi

open Mubayi

/-- **Lemma 3.1.** `avg ∏_u g_u ≤ ∏_u (avg g_u^s)^{1/s}`. -/
theorem holder_amgm {Y : Type*} [Fintype Y] [Nonempty Y] (s : ℕ) (hs : 1 ≤ s)
    (g : Fin s → Y → ℝ) (hg : ∀ u y, 0 ≤ g u y) :
    avg (fun y => ∏ u, g u y) ≤ ∏ u, (avg fun y => g u y ^ s) ^ ((1 : ℝ) / s) := by
  have hs0 : s ≠ 0 := by omega
  have hsR : (0 : ℝ) < s := by exact_mod_cast hs
  set A : Fin s → ℝ := fun u => avg fun y => g u y ^ s with hA
  have hA0 : ∀ u, 0 ≤ A u := fun u => avg_nonneg fun y => pow_nonneg (hg u y) _
  by_cases hz : ∃ u, A u = 0
  · obtain ⟨u, hu⟩ := hz
    have hgu : ∀ y, g u y = 0 := by
      intro y
      have hsum : ∑ y, g u y ^ s = 0 := by
        have := hu; simp only [hA, avg] at this
        rcases div_eq_zero_iff.mp this with h | h
        · exact h
        · exact absurd h (by exact_mod_cast Fintype.card_ne_zero)
      have := (sum_eq_zero_iff_of_nonneg (fun y _ => pow_nonneg (hg u y) s)).mp hsum y (mem_univ _)
      exact pow_eq_zero_iff hs0 |>.mp this
    have : (fun y => ∏ u, g u y) = fun _ => 0 := by
      funext y; exact prod_eq_zero (mem_univ u) (hgu y)
    rw [this, avg_const]
    exact prod_nonneg fun u _ => Real.rpow_nonneg (hA0 u) _
  · push Not at hz
    have hApos : ∀ u, 0 < A u := fun u => lt_of_le_of_ne (hA0 u) (Ne.symm (hz u))
    set c : Fin s → ℝ := fun u => A u ^ ((1 : ℝ) / s) with hc
    have hcpos : ∀ u, 0 < c u := fun u => Real.rpow_pos_of_pos (hApos u) _
    have hcs : ∀ u, c u ^ s = A u := by
      intro u; simp only [hc, one_div]; exact Real.rpow_inv_natCast_pow (hA0 u) hs0
    -- pointwise AM-GM
    have hpt : ∀ y, ∏ u, g u y ≤ (∏ u, c u) * ∑ u, (1 / (s : ℝ)) * (g u y / c u) ^ s := by
      intro y
      have hgm := Real.geom_mean_le_arith_mean_weighted (s := (univ : Finset (Fin s)))
        (fun _ => 1 / (s : ℝ)) (fun u => (g u y / c u) ^ s)
        (fun _ _ => by positivity) (by simp [card_univ]; field_simp)
        (fun u _ => pow_nonneg (div_nonneg (hg u y) (hcpos u).le) _)
      have hl : ∏ u, ((g u y / c u) ^ s) ^ (1 / (s : ℝ)) = (∏ u, g u y) / ∏ u, c u := by
        rw [eq_div_iff (prod_pos fun u _ => hcpos u).ne', ← prod_mul_distrib]
        refine prod_congr rfl fun u _ => ?_
        rw [one_div, Real.pow_rpow_inv_natCast (div_nonneg (hg u y) (hcpos u).le) hs0]
        field_simp [(hcpos u).ne']
      rw [hl] at hgm
      have hP : 0 < ∏ u, c u := prod_pos fun u _ => hcpos u
      have hgm := (div_le_iff₀ hP).mp hgm
      linarith [mul_comm (∏ u, c u) (∑ u, (1 / (s : ℝ)) * (g u y / c u) ^ s)]
    calc avg (fun y => ∏ u, g u y)
        ≤ avg (fun y => (∏ u, c u) * ∑ u, (1 / (s : ℝ)) * (g u y / c u) ^ s) := avg_le_avg hpt
      _ = (∏ u, c u) * ∑ u, (1 / (s : ℝ)) * (A u / c u ^ s) := by
          rw [avg_mul_left, avg_sum]
          congr 1; refine sum_congr rfl fun u _ => ?_
          rw [avg_mul_left]; congr 1
          simp only [div_pow, hA]; unfold avg; rw [← sum_div, div_div, div_div, mul_comm]
      _ = ∏ u, c u := by
          have : ∀ u, (1 / (s : ℝ)) * (A u / c u ^ s) = 1 / s := by
            intro u; rw [hcs, div_self (hApos u).ne', mul_one]
          simp only [this, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp

namespace Mubayi

variable {h s N : ℕ}

lemma tup_update (X : Lists h s N) (i : Fin h) (z : Fin s → Fin N) (a : Pos h s) :
    tup (Function.update X i z) a = Function.update (tup X a) i (z (a i)) := by
  funext k; by_cases hk : k = i
  · subst hk; simp [tup]
  · simp [tup, Function.update_of_ne hk]

lemma update_tup_update (X : Lists h s N) (i : Fin h) (a : Pos h s) (c : Fin s) (v : Fin N) :
    Function.update (tup X (Function.update a i c)) i v = Function.update (tup X a) i v := by
  funext k; by_cases hk : k = i
  · subst hk; simp
  · simp [tup, Function.update_of_ne hk]

/-- `S_{i,u} J = {a : a with coordinate i replaced by u lies in J}`. -/
def Sh (i : Fin h) (u : Fin s) (J : Finset (Pos h s)) : Finset (Pos h s) :=
  univ.filter fun a => Function.update a i u ∈ J

lemma rho_nonneg (w : (Fin h → Fin N) → ℝ) (hw : ∀ y, 0 ≤ w y) (J : Finset (Pos h s)) :
    0 ≤ rho w J :=
  avg_nonneg fun _ => prod_nonneg fun _ _ => hw _

/-- The function `f_u^X(v)` of the copying step. -/
noncomputable def fx (w : (Fin h → Fin N) → ℝ) (J : Finset (Pos h s)) (i : Fin h) (X : Lists h s N)
    (u : Fin s) (v : Fin N) : ℝ :=
  ∏ b ∈ J with b i = u, w (Function.update (tup X b) i v)

lemma E1 (w : (Fin h → Fin N) → ℝ) (J : Finset (Pos h s)) (i : Fin h) (X : Lists h s N)
    (z : Fin s → Fin N) :
    ∏ a ∈ J, w (tup (Function.update X i z) a) = ∏ u, fx w J i X u (z u) := by
  simp only [tup_update, fx]
  rw [← prod_fiberwise J (fun a => a i)]
  refine prod_congr rfl fun u _ => prod_congr rfl fun a ha => ?_
  rw [(mem_filter.mp ha).2]

lemma E2 (w : (Fin h → Fin N) → ℝ) (J : Finset (Pos h s)) (i : Fin h) (X : Lists h s N)
    (u : Fin s) (z : Fin s → Fin N) :
    ∏ c, fx w J i X u (z c) = ∏ a ∈ Sh i u J, w (tup (Function.update X i z) a) := by
  simp only [tup_update]
  rw [← prod_fiberwise (Sh i u J) (fun a => a i)]
  refine prod_congr rfl fun c _ => ?_
  unfold fx
  refine prod_nbij' (fun b => Function.update b i c) (fun a => Function.update a i u) ?_ ?_ ?_ ?_ ?_
  · intro b hb
    simp only [mem_filter, Sh, mem_univ, true_and, Function.update_idem, Function.update_self] at hb ⊢
    rw [← hb.2, Function.update_eq_self]; exact ⟨hb.1, trivial⟩
  · intro a ha
    simp only [mem_filter, Sh, mem_univ, true_and] at ha ⊢
    simp_all
  · intro b hb
    rw [mem_filter] at hb
    rw [Function.update_idem, ← hb.2, Function.update_eq_self]
  · intro a ha
    rw [mem_filter] at ha
    rw [Function.update_idem, ← ha.2, Function.update_eq_self]
  · intro b hb
    simp only [mem_filter] at hb
    rw [Function.update_self, update_tup_update]

/-- The copying inequality (paper eq. (3.2)), in power form. -/
lemma copy (hs : 1 ≤ s) (hN : 1 ≤ N) (w : (Fin h → Fin N) → ℝ) (hw : ∀ y, 0 ≤ w y)
    (J : Finset (Pos h s)) (i : Fin h) :
    rho w J ^ s ≤ ∏ u, rho w (Sh i u J) := by
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  have hs0 : s ≠ 0 := by omega
  have hfx : ∀ X u v, 0 ≤ fx w J i X u v := fun _ _ _ => prod_nonneg fun _ _ => hw _
  have h1 : rho w J = avg (fun X : Lists h s N => ∏ u, avg (fx w J i X u)) := by
    unfold rho
    rw [avg_update i]
    congr 1; funext X
    simp only [E1, avg_pi]
  have h2 : ∀ u, avg (fun X : Lists h s N => avg (fx w J i X u) ^ s) = rho w (Sh i u J) := by
    intro u
    unfold rho
    rw [avg_update i (fun X => ∏ a ∈ Sh i u J, w (tup X a))]
    congr 1; funext X
    have : avg (fx w J i X u) ^ s = ∏ _c : Fin s, avg (fx w J i X u) := by
      rw [prod_const, card_univ, Fintype.card_fin]
    rw [this, ← avg_pi (fun _ => fx w J i X u)]
    simp only [E2]
  rw [h1]
  refine (pow_le_pow_left₀ (avg_nonneg fun _ => prod_nonneg fun u _ => avg_nonneg (hfx _ u))
    (holder_amgm s hs _ fun u X => avg_nonneg (hfx X u)) s).trans_eq ?_
  rw [← prod_pow]
  refine prod_congr rfl fun u _ => ?_
  rw [h2, one_div]
  exact Real.rpow_inv_natCast_pow (rho_nonneg w hw _) hs0

/-- `T_{D,j} J`: replace the coordinates in `D` by those of `j`. -/
def Tset (D : Finset (Fin h)) (j : Pos h s) (J : Finset (Pos h s)) : Finset (Pos h s) :=
  univ.filter fun a => (fun k => if k ∈ D then j k else a k) ∈ J

lemma Sh_Tset (D : Finset (Fin h)) (i : Fin h) (hi : i ∉ D) (j : Pos h s) (u : Fin s)
    (J : Finset (Pos h s)) :
    Sh i u (Tset D j J) = Tset (insert i D) (Function.update j i u) J := by
  ext a
  simp only [Sh, Tset, mem_filter, mem_univ, true_and]
  have : (fun k => if k ∈ D then j k else Function.update a i u k) =
      (fun k => if k ∈ insert i D then Function.update j i u k else a k) := by
    funext k
    by_cases hk : k = i
    · subst hk; simp [hi]
    · simp [hk]
  rw [this]

lemma rho_empty (hN : 1 ≤ N) (w : (Fin h → Fin N) → ℝ) : rho (s := s) w ∅ = 1 := by
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  unfold rho; simp only [prod_empty]; exact avg_const 1

lemma iter (hs : 1 ≤ s) (hN : 1 ≤ N) (w : (Fin h → Fin N) → ℝ) (hw : ∀ y, 0 ≤ w y)
    (J : Finset (Pos h s)) (D : Finset (Fin h)) :
    rho w J ^ (s ^ h) ≤ ∏ j : Pos h s, rho w (Tset D j J) := by
  have hs0 : s ≠ 0 := by omega
  induction D using Finset.induction_on with
  | empty =>
    have : ∀ j : Pos h s, Tset ∅ j J = J := by
      intro j; ext a; simp [Tset]
    simp only [this, prod_const, card_univ, Fintype.card_fun, Fintype.card_fin, le_refl]
  | insert i D hi ih =>
    refine ih.trans ?_
    set Z : Pos h s → ℝ := fun j => rho w (Tset (insert i D) j J) with hZ
    have hZ0 : ∀ j, 0 ≤ Z j := fun j => rho_nonneg w hw _
    rw [← pow_le_pow_iff_left₀ (prod_nonneg fun j _ => rho_nonneg w hw _)
      (prod_nonneg fun j _ => hZ0 j) hs0, ← prod_pow]
    calc ∏ j : Pos h s, rho w (Tset D j J) ^ s
        ≤ ∏ j : Pos h s, ∏ u, rho w (Sh i u (Tset D j J)) :=
          Finset.prod_le_prod₀ (fun j _ => pow_nonneg (rho_nonneg w hw _) _)
            (fun j _ => copy hs hN w hw _ i)
      _ = ∏ p : Pos h s × Fin s, Z (Function.update p.1 i p.2) := by
          rw [Fintype.prod_prod_type]
          simp only [Sh_Tset D i hi, hZ]
      _ = ∏ p : Pos h s × Fin s, Z p.1 :=
          Fintype.prod_equiv (updEquiv i) _ _ fun _ => rfl
      _ = (∏ j, Z j) ^ s := by
          rw [Fintype.prod_prod_type, ← prod_pow]
          simp only [prod_const, card_univ, Fintype.card_fin]

end Mubayi

open Mubayi

/-- **Lemma 3.2 (weighted Mubayi inequality).** `ρ_w(J) ≤ ρ_w([s]^h)^{|J|/s^h}`
(Lean's `x ^ (0:ℝ) = 1` gives the paper's `J = ∅` convention). -/
theorem weighted_mubayi {h s N : ℕ} (hs : 1 ≤ s) (hN : 1 ≤ N)
    (w : (Fin h → Fin N) → ℝ) (hw : ∀ y, 0 ≤ w y) (J : Finset (Pos h s)) :
    rho w J ≤ rho w (univ : Finset (Pos h s)) ^ ((J.card : ℝ) / (s : ℝ) ^ h) := by
  have hsh : s ^ h ≠ 0 := pow_ne_zero _ (by omega)
  have key := iter hs hN w hw J univ
  have hT : ∀ j : Pos h s, Tset univ j J = if j ∈ J then univ else ∅ := by
    intro j
    split_ifs with hj
    · ext a; simp [Tset, hj]
    · ext a; simp [Tset, hj]
  have hR : ∏ j : Pos h s, rho w (Tset univ j J) = rho w (univ : Finset (Pos h s)) ^ J.card := by
    simp only [hT, apply_ite (rho w), rho_empty hN]
    rw [Fintype.prod_ite_mem, prod_const]
  rw [hR] at key
  have h0 := rho_nonneg w hw J
  have h1 := rho_nonneg w hw (univ : Finset (Pos h s))
  calc rho w J = (rho w J ^ (s ^ h)) ^ ((s ^ h : ℕ)⁻¹ : ℝ) := (Real.pow_rpow_inv_natCast h0 hsh).symm
    _ ≤ (rho w univ ^ J.card) ^ ((s ^ h : ℕ)⁻¹ : ℝ) :=
        Real.rpow_le_rpow (pow_nonneg h0 _) key (by positivity)
    _ = rho w univ ^ ((J.card : ℝ) / (s : ℝ) ^ h) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul h1, div_eq_mul_inv]
        push_cast; rfl

end P3LemmaB
