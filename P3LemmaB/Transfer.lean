/- Transfer of Lemma B from the internal form (`lemmaB_core`, classes `Fin N`) to the paper's
setting (`LemmaBStatement`). -/
import P3LemmaB.Statement
import P3LemmaB.Core

open Finset

universe u

namespace P3LemmaB.Transfer

set_option linter.unusedSectionVars false

variable {α : Type u} [DecidableEq α] {h N : ℕ}

/-- Coordinate embeddings `Fin N ↪ α` onto `V i`. -/
noncomputable def emb (V : Fin h → Finset α) (hV : ∀ i, (V i).card = N) (i : Fin h) : Fin N ↪ α :=
  ((Fintype.equivFinOfCardEq (by simp [hV i] : Fintype.card (V i) = N)).symm.toEmbedding).trans
    (Function.Embedding.subtype _)

lemma emb_mem (V : Fin h → Finset α) (hV : ∀ i, (V i).card = N) (i : Fin h) (a : Fin N) :
    emb V hV i a ∈ V i := by
  simp [emb]

lemma emb_surj (V : Fin h → Finset α) (hV : ∀ i, (V i).card = N) (i : Fin h) {x : α}
    (hx : x ∈ V i) : ∃ a, emb V hV i a = x := by
  refine ⟨Fintype.equivFinOfCardEq (by simp [hV i] : Fintype.card (V i) = N) ⟨x, hx⟩, ?_⟩
  simp [emb]

/-- `Φ y = (e₁(y₁), …, e_h(y_h))`. -/
noncomputable def Phi (V : Fin h → Finset α) (hV : ∀ i, (V i).card = N) :
    (Fin h → Fin N) ↪ (Fin h → α) where
  toFun y i := emb V hV i (y i)
  inj' y z hyz := by
    funext i
    exact (emb V hV i).injective (congrFun hyz i)

lemma Phi_apply (V : Fin h → Finset α) (hV : ∀ i, (V i).card = N) (y : Fin h → Fin N) (i : Fin h) :
    Phi V hV y i = emb V hV i (y i) := rfl

lemma Phi_injective_tuple (V : Fin h → Finset α) (hV : ∀ i, (V i).card = N)
    (hdisj : Pairwise (fun i j => Disjoint (V i) (V j))) (y : Fin h → Fin N) :
    Function.Injective (Phi V hV y) := by
  intro i j hij
  by_contra hne
  have := Finset.disjoint_left.mp (hdisj hne) (emb_mem V hV i (y i))
  rw [Phi_apply, Phi_apply] at hij
  rw [hij] at this
  exact this (emb_mem V hV j (y j))

/-- The local conditions: `Q K f` iff `{e_i(f i) : i ∈ K} ∈ P`. -/
noncomputable def Qloc (V : Fin h → Finset α) (hV : ∀ i, (V i).card = N) (P : Finset (Finset α)) :
    (K : Finset (Fin h)) → (K → Fin N) → Bool :=
  fun K f => decide ((K.attach.image fun i => emb V hV i.1 (f i)) ∈ P)

lemma piFinset_eq_map (V : Fin h → Finset α) (hV : ∀ i, (V i).card = N) :
    Fintype.piFinset V = (univ : Finset (Fin h → Fin N)).map (Phi V hV) := by
  ext x
  simp only [Fintype.mem_piFinset, mem_map, mem_univ, true_and]
  constructor
  · intro hx
    choose y hy using fun i => emb_surj V hV i (hx i)
    exact ⟨y, funext hy⟩
  · rintro ⟨y, rfl⟩ i
    exact emb_mem V hV i (y i)

lemma cliqueSet_eq_map (V : Fin h → Finset α) (hV : ∀ i, (V i).card = N)
    (hdisj : Pairwise (fun i j => Disjoint (V i) (V j))) (k : ℕ) (P : Finset (Finset α)) :
    cliqueSet V k P = (cset k (Qloc V hV P)).map (Phi V hV) := by
  unfold cliqueSet cset
  rw [piFinset_eq_map V hV, filter_map]
  congr 1
  apply Finset.filter_congr
  intro y _
  simp only [Function.comp]
  have himg : (univ : Finset (Fin h)).image (Phi V hV y) =
      (univ : Finset (Fin h)).map ⟨Phi V hV y, Phi_injective_tuple V hV hdisj y⟩ := by
    rw [map_eq_image]; rfl
  rw [himg, powersetCard_map]
  have key : ∀ K : Finset (Fin h), (K.attach.image fun i : K => emb V hV i.1 (y i.1)) =
      K.map ⟨Phi V hV y, Phi_injective_tuple V hV hdisj y⟩ := by
    intro K; ext x; simp [Phi_apply]
  simp only [Finset.subset_iff, mem_map, Qloc, decide_eq_true_eq, key]
  constructor
  · intro H K hK
    exact H ⟨K, hK, rfl⟩
  · rintro H _ ⟨K, hK, rfl⟩
    exact H K hK

lemma piFinset_map_emb (V : Fin h → Finset α) (hV : ∀ i, (V i).card = N)
    (U' : Fin h → Finset (Fin N)) :
    Fintype.piFinset (fun i => (U' i).map (emb V hV i)) = (Fintype.piFinset U').map (Phi V hV) := by
  ext x
  simp only [Fintype.mem_piFinset, mem_map]
  constructor
  · intro hx
    choose y hy hyx using hx
    exact ⟨y, hy, funext hyx⟩
  · rintro ⟨y, hy, rfl⟩ i
    exact ⟨y i, hy i, rfl⟩

theorem lemmaB_of_core : LemmaBStatement.{u} := by
  intro α _ h k N t V P Good hk hkh hV hdisj hsig hGood ht htN hcond
  set Φ := Phi V hV
  set Q := Qloc V hV P
  have hC : cliqueSet V k P = (cset k Q).map Φ := cliqueSet_eq_map V hV hdisj k P
  set Good' : Finset (Fin h → Fin N) := (cset k Q).filter fun y => Φ y ∈ Good with hGood'
  have hGG : Good'.map Φ = Good := by
    have : Good'.map Φ = ((cset k Q).map Φ).filter (· ∈ Good) := by
      rw [filter_map]; rfl
    rw [this, ← hC]
    rw [Finset.filter_mem_eq_inter, inter_eq_right.mpr hGood]
  have hsub : Good' ⊆ cset k Q := filter_subset _ _
  have hcard : (cliqueSet V k P).card = (cset k Q).card := by rw [hC, card_map]
  have hsd : (cliqueSet V k P \ Good).card = (cset k Q \ Good').card := by
    rw [hC, ← hGG, ← Finset.map_sdiff, card_map]
  have hsigma : sigma V k P N = sigmaC (cset k Q) := by
    simp only [sigma, sigmaC, hcard]
  have hkappa : kappa V k P Good = kappaC (cset k Q) Good' := by
    simp only [kappa, kappaC, hcard, hsd]
  have hCpos : 0 < (cset k Q).card := by
    rcases Nat.eq_zero_or_pos (cset k Q).card with h0 | h0
    · exfalso
      rw [sigma, hcard, h0] at hsig
      simp at hsig
    · exact h0
  rw [hsigma] at hcond
  obtain ⟨U', hU'card, hU'sub, hU'bd⟩ := lemmaB_core hk hkh Q Good' hsub hCpos ht htN hcond
  refine ⟨fun i => (U' i).map (emb V hV i), fun i => ⟨?_, by simp [hU'card i]⟩, ?_, ?_⟩
  · intro x hx
    obtain ⟨a, -, rfl⟩ := mem_map.mp hx
    exact emb_mem V hV i a
  · rw [piFinset_map_emb, hC]
    exact map_subset_map.mpr hU'sub
  · rw [hkappa, piFinset_map_emb]
    conv_lhs => rw [← hGG, ← Finset.map_sdiff, card_map]
    exact hU'bd

end P3LemmaB.Transfer

/-! ## Corollary 2.1 from Lemma B (paper: Proof of Corollary 2.1) -/

section
open Filter Real

namespace P3LemmaB.Cor

lemma eventually_sqrt_bound (c : ℝ) (hc : 0 < c) :
    ∀ᶠ x : ℝ in atTop, exp 1 * (1 + c * logb 2 x) ≤ √x := by
  have hlog2 : 0 < log 2 := log_pos one_lt_two
  have he : 0 < exp 1 := exp_pos 1
  set ε := log 2 / (2 * exp 1 * c) with hε
  have hεpos : 0 < ε := by positivity
  have h1 := (isLittleO_log_rpow_atTop (r := 1/2) (by norm_num)).bound hεpos
  filter_upwards [h1, eventually_ge_atTop ((2 * exp 1) ^ 2)] with x hx hx2
  have hx0 : 0 ≤ x := le_trans (by positivity) hx2
  have hsq : x ^ (1/2 : ℝ) = √x := (sqrt_eq_rpow x).symm
  rw [Real.norm_eq_abs, Real.norm_eq_abs, hsq, abs_of_nonneg (sqrt_nonneg x)] at hx
  have hlx : log x ≤ ε * √x := le_trans (le_abs_self _) hx
  have h2e : 2 * exp 1 ≤ √x := Real.le_sqrt_of_sq_le hx2
  have : exp 1 * c * log x ≤ log 2 * √x / 2 := by
    calc exp 1 * c * log x ≤ exp 1 * c * (ε * √x) := by gcongr
      _ = log 2 * √x / 2 := by rw [hε]; field_simp
  rw [logb, mul_add, mul_one]
  have : exp 1 * (c * (log x / log 2)) = exp 1 * c * log x / log 2 := by ring
  rw [this]
  have : exp 1 * c * log x / log 2 ≤ √x / 2 := by
    rw [div_le_iff₀ hlog2]; linarith
  linarith

lemma exists_N0 (c A : ℝ) (hc : 0 < c) : ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    1 ≤ (N : ℝ) ∧ A ≤ logb 2 N ∧ exp 1 * (1 + c * logb 2 N) ≤ √(N : ℝ) := by
  have H : ∀ᶠ x : ℝ in atTop, 1 ≤ x ∧ A ≤ logb 2 x ∧ exp 1 * (1 + c * logb 2 x) ≤ √x :=
    (eventually_ge_atTop 1).and (((tendsto_logb_atTop one_lt_two).eventually_ge_atTop A).and
      (eventually_sqrt_bound c hc))
  exact eventually_atTop.mp (tendsto_natCast_atTop_atTop.eventually H)

theorem corollary21_of_lemmaB (hB : LemmaBStatement.{u}) : Corollary21Statement.{u} := by
  intro h k σ₀ hk hkh hσ0 hσ1
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  have hm : 1 ≤ m := by omega
  have hm0 : m ≠ 0 := by omega
  set C : ℝ := (h.choose (m + 1) : ℝ) with hCdef
  have hCpos : 0 < C := Nat.cast_pos.mpr (Nat.choose_pos hkh)
  set c : ℝ := σ₀ / (2 ^ (m + 1 + 4) * C) with hcdef
  have hc : 0 < c := by positivity
  obtain ⟨N₀, hN₀⟩ := exists_N0 c (max 1 (max (2 ^ m / c) ((4 / 3) * (2 + logb 2 h)))) hc
  refine ⟨N₀, ?_⟩
  intro α _ N V P Good hN hV hdisj hσ hGood
  obtain ⟨hN1, hA, hsq⟩ := hN₀ N hN
  set L := logb 2 (N : ℝ) with hLdef
  have hL1 : 1 ≤ L := le_trans (le_max_left _ _) hA
  have hLm : 2 ^ m / c ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hA
  have hLh : (4 / 3) * (2 + logb 2 h) ≤ L :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hA
  have hcL : 2 ^ m ≤ c * L := by
    rw [div_le_iff₀ hc] at hLm; linarith
  set x : ℝ := (c * L) ^ ((m : ℝ)⁻¹) with hxdef
  have hT : corT h (m + 1) σ₀ N = ⌊x⌋₊ := by
    unfold corT
    congr 2
    · rw [hcdef]; ring
    · push_cast; ring
  rw [hT]
  set t := ⌊x⌋₊ with htdef
  have hcL1 : 1 ≤ c * L := le_trans (one_le_pow₀ (by norm_num)) hcL
  have hx_le : x ≤ c * L := by
    calc x ≤ (c * L) ^ (1 : ℝ) :=
          rpow_le_rpow_of_exponent_le hcL1 (inv_le_one_of_one_le₀ (by exact_mod_cast hm))
      _ = c * L := rpow_one _
  have hxpow : x ^ m = c * L := rpow_inv_natCast_pow (by linarith) hm0
  have hx2 : 2 ≤ x := by
    calc (2 : ℝ) = ((2 : ℝ) ^ m) ^ ((m : ℝ)⁻¹) := (pow_rpow_inv_natCast (by norm_num) hm0).symm
      _ ≤ x := rpow_le_rpow (by positivity) hcL (by positivity)
  have ht2 : 2 ≤ t := Nat.le_floor (by exact_mod_cast hx2)
  have htx : (t : ℝ) ≤ x := Nat.floor_le (by linarith)
  have ht2r : (2 : ℝ) ≤ t := by exact_mod_cast ht2
  have ht0 : (0 : ℝ) < t := by linarith
  have he1 : 1 < exp 1 := by
    have := add_one_lt_exp (x := 1) one_ne_zero; linarith
  have hsqN : exp 1 * t ≤ √(N : ℝ) := by
    have : exp 1 * t ≤ exp 1 * (1 + c * L) := by gcongr; linarith
    linarith
  have hNpos : (0 : ℝ) < N := by linarith
  have hsqrtN_le : √(N : ℝ) ≤ N := by
    rw [Real.sqrt_le_iff]; constructor <;> nlinarith
  have htN : t ≤ N := by
    have : (t : ℝ) ≤ N := by nlinarith
    exact_mod_cast this
  have hσpos : 0 < sigma V (m + 1) P N := lt_of_lt_of_le hσ0 hσ
  apply hB h (m + 1) N t V P Good hk hkh hV hdisj hσpos hGood ht2 htN
  have hterm : 2 * C * (2 * (t : ℝ)) ^ (m + 1) / sigma V (m + 1) P N ≤ t * L / 8 := by
    have htm : (t : ℝ) ^ m ≤ c * L := hxpow ▸ pow_le_pow_left₀ ht0.le htx m
    calc 2 * C * (2 * (t : ℝ)) ^ (m + 1) / sigma V (m + 1) P N
        ≤ 2 * C * (2 * (t : ℝ)) ^ (m + 1) / σ₀ := div_le_div_of_nonneg_left (by positivity) hσ0 hσ
      _ = 2 * C * 2 ^ (m + 1) * (t : ℝ) ^ m * t / σ₀ := by ring
      _ ≤ 2 * C * 2 ^ (m + 1) * (c * L) * t / σ₀ := by gcongr
      _ = t * L / 8 := by rw [hcdef]; field_simp; ring
  have hrhs : L / 2 ≤ logb 2 (N / (exp 1 * t)) := by
    have hsqpos : 0 < √(N : ℝ) := sqrt_pos.mpr hNpos
    have h1 : √(N : ℝ) ≤ N / (exp 1 * t) := by
      rw [le_div_iff₀ (by positivity)]
      calc √(N : ℝ) * (exp 1 * t) ≤ √(N : ℝ) * √(N : ℝ) := by gcongr
        _ = N := mul_self_sqrt hNpos.le
    have h2 : logb 2 √(N : ℝ) = L / 2 := by
      rw [sqrt_eq_rpow, logb_rpow_eq_mul_logb_of_pos hNpos]; ring
    rw [← h2]
    exact logb_le_logb_of_le one_lt_two hsqpos h1
  have hfin : 2 + logb 2 h ≤ 3 * t * L / 8 := by
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ t - 2) (by linarith : (0 : ℝ) ≤ L)]
  have : t * L / 2 ≤ t * logb 2 (N / (exp 1 * t)) := by
    have := mul_le_mul_of_nonneg_left hrhs ht0.le; linarith
  linarith

end P3LemmaB.Cor

end
