/- M6: Lemma 3.7 (distinct entries). -/
import P3LemmaB.Defs

open Finset

namespace P3LemmaB

namespace DistinctAux

/-- Lists whose `i`-th list takes all its values in `T`. -/
def piece (h s N : ℕ) (i : Fin h) (T : Finset (Fin N)) : Finset (Lists h s N) :=
  Fintype.piFinset fun i' => if i' = i then Fintype.piFinset (fun _ : Fin s => T) else univ

lemma card_piece (h s N : ℕ) (i : Fin h) (T : Finset (Fin N)) :
    (piece h s N i T).card = T.card ^ s * (N ^ s) ^ (h - 1) := by
  unfold piece
  rw [Fintype.card_piFinset, ← Finset.mul_prod_erase _ _ (mem_univ i)]
  simp only [ite_true]
  rw [Finset.prod_congr rfl (g := fun _ => N ^ s)]
  · simp [Finset.card_erase_of_mem]
  · intro x hx
    simp only [Finset.ne_of_mem_erase hx, ite_false]
    simp

lemma short_sub (h s N t : ℕ) (ht : 1 ≤ t) (htN : t ≤ N) :
    shortEvent (h := h) (s := s) (N := N) t ⊆
      univ.biUnion fun i => (powersetCard (t - 1) (univ : Finset (Fin N))).biUnion
        fun T => piece h s N i T := by
  intro X hX
  simp only [shortEvent, mem_filter, mem_univ, true_and] at hX
  obtain ⟨i, hi⟩ := hX
  obtain ⟨T, hT, hTc⟩ := Finset.exists_superset_card_eq (s := univ.image (X i)) (n := t - 1)
    (by omega) (by simp; omega)
  simp only [mem_biUnion, mem_univ, true_and, mem_powersetCard, subset_univ]
  refine ⟨i, T, hTc, ?_⟩
  simp only [piece, Fintype.mem_piFinset]
  intro i'
  split_ifs with h'
  · subst h'
    simp only [Fintype.mem_piFinset]
    intro j
    exact hT (mem_image_of_mem _ (mem_univ j))
  · exact mem_univ _

lemma key (r N : ℕ) (hr : 1 ≤ r) (hN : r + 1 ≤ N) :
    ((N.choose r : ℕ) : ℝ) * (r : ℝ) ^ (2 * (r + 1))
      < (Real.exp 1 * ((r : ℝ) + 1)) ^ (r + 1) * (N : ℝ) ^ (r + 1) := by
  have hC : ((N.choose r : ℕ) : ℝ) ≤ (N : ℝ) ^ r / (r.factorial : ℝ) := Nat.choose_le_pow_div r N
  have hE : (r : ℝ) ^ r / (r.factorial : ℝ) ≤ Real.exp r := Real.pow_div_factorial_le_exp _ (by positivity) r
  have hfac : (0 : ℝ) < r.factorial := by exact_mod_cast Nat.factorial_pos r
  have hrpos : (0 : ℝ) < r := by exact_mod_cast hr
  have hNr : (r : ℝ) < N := by exact_mod_cast (show r < N by omega)
  have hE' : (r : ℝ) ^ r ≤ Real.exp r * r.factorial := by
    rwa [div_le_iff₀ hfac] at hE
  have h1 : ((N.choose r : ℕ) : ℝ) * (r : ℝ) ^ (2 * (r + 1))
      ≤ (N : ℝ) ^ r * Real.exp r * (r : ℝ) ^ (r + 2) := by
    have : (r : ℝ) ^ (2 * (r + 1)) = r ^ r * r ^ (r + 2) := by rw [← pow_add]; ring_nf
    rw [this]
    calc ((N.choose r : ℕ) : ℝ) * (r ^ r * r ^ (r + 2))
        ≤ (N : ℝ) ^ r / (r.factorial : ℝ) * ((Real.exp r * r.factorial) * r ^ (r + 2)) := by
          gcongr
      _ = (N : ℝ) ^ r * Real.exp r * (r : ℝ) ^ (r + 2) := by field_simp
  have h2 : (r : ℝ) ^ (r + 2) < N * ((r : ℝ) + 1) ^ (r + 1) := by
    rw [pow_succ']
    have : (r : ℝ) ^ (r + 1) ≤ ((r : ℝ) + 1) ^ (r + 1) := by gcongr; linarith
    calc (r : ℝ) * r ^ (r + 1) < N * r ^ (r + 1) := by gcongr
      _ ≤ N * ((r : ℝ) + 1) ^ (r + 1) := by gcongr
  have h3 : Real.exp r ≤ Real.exp 1 ^ (r + 1) := by
    rw [← Real.exp_natCast_mul]; apply Real.exp_le_exp.mpr; push_cast; linarith
  calc _ ≤ (N : ℝ) ^ r * Real.exp r * (r : ℝ) ^ (r + 2) := h1
    _ < (N : ℝ) ^ r * Real.exp r * (N * ((r : ℝ) + 1) ^ (r + 1)) := by
        have : (0:ℝ) < (N : ℝ) ^ r * Real.exp r := by
          have : (0:ℝ) < N := by linarith
          positivity
        gcongr
    _ ≤ (N : ℝ) ^ r * Real.exp 1 ^ (r + 1) * (N * ((r : ℝ) + 1) ^ (r + 1)) := by gcongr
    _ = _ := by rw [mul_pow, pow_succ (N : ℝ)]; ring

end DistinctAux

open DistinctAux in
/-- **Lemma 3.7.** With `s = 2t`, `Pr[some list has ≤ t−1 distinct entries] < h (e t / N)^t`. -/
theorem distinct_entries {h t N : ℕ} (hh : 1 ≤ h) (ht : 2 ≤ t) (htN : t ≤ N) :
    ((shortEvent (h := h) (s := 2 * t) (N := N) t).card : ℝ)
      < (h : ℝ) * (Real.exp 1 * t / N) ^ t * (Fintype.card (Lists h (2 * t) N) : ℝ) := by
  obtain ⟨r, rfl⟩ : ∃ r, t = r + 1 := ⟨t - 1, by omega⟩
  have hcard : (shortEvent (h := h) (s := 2 * (r + 1)) (N := N) (r + 1)).card
      ≤ h * (N.choose r * (r ^ (2 * (r + 1)) * (N ^ (2 * (r + 1))) ^ (h - 1))) := by
    refine (card_le_card (short_sub h _ N (r + 1) (by omega) htN)).trans ?_
    refine (card_biUnion_le).trans ?_
    refine (sum_le_sum fun i _ => card_biUnion_le).trans ?_
    have hin : ∑ T ∈ powersetCard (r + 1 - 1) (univ : Finset (Fin N)),
        (piece h (2 * (r + 1)) N ⟨0, by omega⟩ T).card = N.choose r * (r ^ (2 * (r + 1)) * (N ^ (2 * (r + 1))) ^ (h - 1)) := by
      rw [Finset.sum_congr rfl (g := fun _ => r ^ (2 * (r + 1)) * (N ^ (2 * (r + 1))) ^ (h - 1))]
      · simp
      · intro T hT
        rw [card_piece, (mem_powersetCard.mp hT).2]; simp
    simp only [card_piece] at hin ⊢
    rw [hin]; simp
  have hL : Fintype.card (Lists h (2 * (r + 1)) N) = (N ^ (2 * (r + 1))) ^ h := by
    simp [Lists]
  rw [hL]
  have hcard' := (Nat.cast_le (α := ℝ)).mpr hcard
  push_cast at hcard'
  refine lt_of_le_of_lt hcard' ?_
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hk := key r N (by omega) htN
  obtain ⟨m, hm⟩ : ∃ m, h = m + 1 := ⟨h - 1, by omega⟩
  subst hm
  simp only [Nat.add_sub_cancel]
  have hhpos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  have hM : (0 : ℝ) < ((N : ℝ) ^ (2 * (r + 1))) ^ m := by positivity
  push_cast
  have : (Real.exp 1 * ((r : ℝ) + 1) / N) ^ (r + 1) * ((N : ℝ) ^ (2 * (r + 1))) ^ (m + 1)
      = ((Real.exp 1 * ((r : ℝ) + 1)) ^ (r + 1) * (N : ℝ) ^ (r + 1)) * ((N : ℝ) ^ (2 * (r + 1))) ^ m := by
    rw [div_pow, pow_succ _ m]
    field_simp
    ring
  rw [mul_assoc _ ((Real.exp 1 * ((r : ℝ) + 1) / N) ^ (r + 1)), this]
  have hhpos' : (0:ℝ) < (m:ℝ) + 1 := by positivity
  apply mul_lt_mul_of_pos_left _ hhpos'
  rw [← mul_assoc]
  exact mul_lt_mul_of_pos_right hk hM

end P3LemmaB
