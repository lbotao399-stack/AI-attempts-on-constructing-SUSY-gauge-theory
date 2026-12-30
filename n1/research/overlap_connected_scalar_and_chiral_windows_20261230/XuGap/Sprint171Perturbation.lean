import XuGap.Sprint171MixedJet

/-! Invert the *reference* moment table once, before estimating
individual errors. This preserves cancellations among the linear terms. -/
noncomputable section
open Finset XuGap.Sprint110
namespace XuGap.Sprint171
variable {n : ℕ}

def reference (n : ℕ) : Table (Fin n) := fun T => evenM T.card
def withRoot (n : ℕ) : Table (Fin n) := fun T => evenM (T.card+1)
def reciprocal (j : ℕ) : ℂ :=
  if j = 0 then 1 else if j = 2 then -1 else if j = 4 then 5 else 0
def inverseTable (n : ℕ) : Table (Fin n) := fun T => reciprocal T.card
def unitTable (n : ℕ) : Table (Fin n) := fun T => if T = ∅ then 1 else 0

theorem inverse_coefficients (j : ℕ) (hj : j ≤ 5) :
    ∑ k ∈ range (j+1), j.choose k • (evenM k * reciprocal (j-k)) =
      if j = 0 then 1 else 0 := by
  interval_cases j <;>
    norm_num [sum_range_succ, Nat.choose, reciprocal, evenM, nsmul_eq_mul]

theorem inverse_right (hn : n ≤ 5) :
    conv (reference n) (inverseTable n) = unitTable n := by
  funext S
  have hs : S.card ≤ 5 := (card_le_univ S).trans (by simpa using hn)
  unfold conv unitTable
  have hv := inverse_coefficients S.card hs
  simp only [card_eq_zero] at hv
  rw [sum_powerset, ← hv]
  apply sum_congr rfl
  intro j _
  rw [← card_powersetCard j S, ← sum_const]
  apply sum_congr rfl
  intro T hT
  obtain ⟨ht, hj⟩ := mem_powersetCard.mp hT
  simp only [reference, inverseTable, card_sdiff ht, hj]

theorem conv_identity (a : Table (Fin n)) : conv a (unitTable n) = a := by
  funext S
  unfold conv unitTable
  rw [sum_eq_single_of_mem S (mem_powerset.mpr (Subset.refl S))]
  · simp
  · intro T ht hne
    have h : S \ T ≠ ∅ := fun hz => hne (Subset.antisymm (mem_powerset.mp ht)
      (sdiff_eq_empty_iff_subset.mp hz))
    simp [h]

def forcing (f g : Table (Fin n)) : Table (Fin n) :=
  g - withRoot n - conv (jet f g) (f - reference n)

theorem perturbation (hn : n ≤ 5) (f g : Table (Fin n)) (hf : f ∅ = 1) :
    jet f g - jet (reference n) (withRoot n) = conv (forcing f g) (inverseTable n) := by
  have hh : conv (jet f g - jet (reference n) (withRoot n)) (reference n) = forcing f g := by
    funext S
    simp only [forcing, conv, Pi.sub_apply, mul_sub, sub_mul, sum_sub_distrib]
    rw [jet_identity f g hf, jet_identity (reference n) (withRoot n) (by rfl)]
    ring
  rw [← hh, conv_assoc, inverse_right hn, conv_identity]

def combine (A B : ℕ → ℝ) (j : ℕ) : ℝ :=
  ∑ k ∈ range (j+1), j.choose k • (A k * B (j-k))

theorem conv_bound (a b : Table (Fin n)) (S : Finset (Fin n)) (A B : ℕ → ℝ)
    (h : ∀ T ⊆ S, ‖a T * b (S \ T)‖ ≤ A T.card * B (S \ T).card) :
    ‖conv a b S‖ ≤ combine A B S.card := by
  unfold conv combine
  refine (norm_sum_le _ _).trans ?_
  rw [sum_powerset]
  apply sum_le_sum
  intro j _
  rw [← card_powersetCard j S, ← sum_const]
  apply sum_le_sum
  intro T hT
  obtain ⟨ht, hj⟩ := mem_powersetCard.mp hT
  simpa only [card_sdiff ht, hj] using h T ht

/-- Input errors on the nonempty even sublists, and zero on odd sublists. -/
def noise (t : ℝ) (j : ℕ) := if j = 0 ∨ j % 2 = 1 then 0 else t
def error (t : ℝ) (j : ℕ) :=
  if j = 1 then t else if j = 3 then 7*t+3*t^2 else
  if j = 5 then 91*t+105*t^2+30*t^3 else 0
def amplitude (t : ℝ) (j : ℕ) := error t j + ‖plateau j‖
def residual (t : ℝ) (j : ℕ) := noise t (j+1) + combine (amplitude t) (noise t) j

theorem residual_formula (t : ℝ) (j : ℕ) (hj : j ≤ 5) :
    residual t j = if j = 1 then t else if j = 3 then 4*t+3*t^2 else
      if j = 5 then 26*t+75*t^2+30*t^3 else 0 := by
  interval_cases j <;>
    norm_num [residual, combine, sum_range_succ, Nat.choose, nsmul_eq_mul,
      amplitude, error, plateau, noise] <;> ring

theorem error_formula (t : ℝ) (j : ℕ) (hj : j ≤ 5) :
    combine (residual t) (fun k => ‖reciprocal k‖) j = error t j := by
  have hr : ∀ i, i ≤ 5 → residual t i = if i = 1 then t else if i = 3 then 4*t+3*t^2 else
      if i = 5 then 26*t+75*t^2+30*t^3 else 0 := residual_formula t
  interval_cases j <;>
    norm_num [combine, sum_range_succ, Nat.choose, nsmul_eq_mul, reciprocal, error, hr] <;> ring

end XuGap.Sprint171

#print axioms XuGap.Sprint171.inverse_coefficients
#print axioms XuGap.Sprint171.inverse_right
#print axioms XuGap.Sprint171.conv_identity
#print axioms XuGap.Sprint171.perturbation
#print axioms XuGap.Sprint171.conv_bound
#print axioms XuGap.Sprint171.residual_formula
#print axioms XuGap.Sprint171.error_formula
