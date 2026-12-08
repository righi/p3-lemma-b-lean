/-
Core definitions for the proof of Lemma B (paper §3). Internal setting: every class is `Fin N`.
The clique set is given by "local conditions" `Q K` on the restriction of a tuple to a `k`-set `K`
of classes (paper Remark 3.8(a)); `Transfer.lean` maps the paper's `C(P)` to this form.
DO NOT CHANGE the definitions in this file without coordinating: all proof files depend on them.
-/
import Mathlib

open Finset

namespace P3LemmaB

/-- Uniform average over a finite type (an "expectation" for the uniform distribution). -/
noncomputable def avg {ι : Type*} [Fintype ι] (f : ι → ℝ) : ℝ :=
  (∑ i, f i) / (Fintype.card ι : ℝ)

/-- `X ∈ 𝒳 = V₁^s × ⋯ × V_h^s`: list `i` is `X i : Fin s → Fin N`. -/
abbrev Lists (h s N : ℕ) := Fin h → Fin s → Fin N

/-- Positions `a ∈ [s]^h`. -/
abbrev Pos (h s : ℕ) := Fin h → Fin s

/-- `x_a = (x_{1,a₁}, …, x_{h,a_h})`. -/
def tup {h s N : ℕ} (X : Lists h s N) (a : Pos h s) : Fin h → Fin N := fun i => X i (a i)

/-- Weighted density `ρ_w(J) = E ∏_{a ∈ J} w(x_a)`. -/
noncomputable def rho {h s N : ℕ} (w : (Fin h → Fin N) → ℝ) (J : Finset (Pos h s)) : ℝ :=
  avg fun X : Lists h s N => ∏ a ∈ J, w (tup X a)

/-- The clique set determined by local conditions `Q K` on `k`-sets `K` of classes. -/
def cset {h N : ℕ} (k : ℕ) (Q : (K : Finset (Fin h)) → (K → Fin N) → Bool) :
    Finset (Fin h → Fin N) :=
  univ.filter fun y => ∀ K ∈ powersetCard k (univ : Finset (Fin h)), Q K (fun i => y i) = true

/-- `S(X) = {a : x_a ∈ C}`. -/
def Sset {h s N : ℕ} (C : Finset (Fin h → Fin N)) (X : Lists h s N) : Finset (Pos h s) :=
  univ.filter fun a => tup X a ∈ C

/-- `D(X) = {a : x_a ∈ C ∖ Good}`. -/
def Dset {h s N : ℕ} (C Good : Finset (Fin h → Fin N)) (X : Lists h s N) : Finset (Pos h s) :=
  univ.filter fun a => tup X a ∈ C \ Good

/-- `σ = |C| / N^h`. -/
noncomputable def sigmaC {h N : ℕ} (C : Finset (Fin h → Fin N)) : ℝ :=
  (C.card : ℝ) / (N : ℝ) ^ h

/-- `κ = |C ∖ Good| / |C|`. -/
noncomputable def kappaC {h N : ℕ} (C Good : Finset (Fin h → Fin N)) : ℝ :=
  ((C \ Good).card : ℝ) / (C.card : ℝ)

/-- `w_λ = 1_Good + λ·1_{C∖Good}` (for `Good ⊆ C`). -/
noncomputable def wlam {h N : ℕ} (C Good : Finset (Fin h → Fin N)) (lam : ℝ) (y : Fin h → Fin N) : ℝ :=
  if y ∈ C then (if y ∈ Good then 1 else lam) else 0

/-- `Φ_λ = ρ_{w_λ}([s]^h)`. -/
noncomputable def Phi {h N : ℕ} (s : ℕ) (C Good : Finset (Fin h → Fin N)) (lam : ℝ) : ℝ :=
  rho (s := s) (wlam C Good lam) (univ : Finset (Pos h s))

/-- `Θ = C(h,k) s^k / σ`. -/
noncomputable def Theta {h N : ℕ} (k s : ℕ) (C : Finset (Fin h → Fin N)) : ℝ :=
  (h.choose k : ℝ) * (s : ℝ) ^ k / sigmaC C

/-- The event "X full and |D(X)| ≤ 2κ s^h" (Cor. 3.6). -/
noncomputable def goodEvent {h s N : ℕ} (C Good : Finset (Fin h → Fin N)) : Finset (Lists h s N) :=
  univ.filter fun X => Sset C X = univ ∧ ((Dset C Good X).card : ℝ) ≤ 2 * kappaC C Good * (s : ℝ) ^ h

/-- The event "some list has at most t−1 distinct entries" (Lemma 3.7). -/
def shortEvent {h s N : ℕ} (t : ℕ) : Finset (Lists h s N) :=
  univ.filter fun X => ∃ i, (univ.image (X i)).card < t

end P3LemmaB
