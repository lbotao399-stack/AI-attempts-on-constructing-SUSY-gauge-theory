import SignedRows.Occurrence

/-! The form is the actual sum over all exterior coordinates, including the empty and fully occupied states. -/
namespace XuGap.SignedRows
noncomputable section
open scoped BigOperators
open ActualWickOrderedRecords851 ActualCanonicalOpenWord851 ActualExteriorCoefficientRead851
open scoped ComplexConjugate
variable {S : Type} [LinearOrder S]
local notation "V" => S →₀ ℂ
local notation "Ext" => ExteriorAlgebra ℂ (S →₀ ℂ)
local notation "Q0" => (0 : QuadraticForm ℂ (S →₀ ℂ))
variable [Fintype S]

def form (x y : Ext) : ℂ :=
  ∑ u : Finset S, conj (actualOutputCoefficient u x) * actualOutputCoefficient u y

def sizeSq (x : Ext) : ℝ := ∑ u : Finset S, ‖actualOutputCoefficient u x‖^2

theorem form_swap (x y : Ext) : conj (form x y) = form y x := by
  simp only [form, map_sum, map_mul, starRingEnd_self_apply, mul_comm]

theorem form_add (x y z : Ext) : form x (y+z) = form x y + form x z := by
  simp only [form, map_add, mul_add, Finset.sum_add_distrib]

theorem form_smul (x y : Ext) (z : ℂ) : form x (z • y) = z * form x y := by
  simp only [form, map_smul, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem form_first (x y : Ext) (z : ℂ) : form (z • x) y = conj z * form x y := by
  rw [← form_swap, form_smul, map_mul, form_swap]

theorem form_sum {I : Type} [Fintype I] (x : Ext) (f : I → Ext) :
    form x (∑ i, f i) = ∑ i, form x (f i) := by
  simp only [form, map_sum, Finset.mul_sum]
  rw [Finset.sum_comm]

theorem form_basis (u v : Finset S) :
    form (actualOutputBasis u) (actualOutputBasis v) = if u=v then 1 else 0 := by
  unfold form
  rw [Finset.sum_eq_single u]
  · simp [actualOutputCoefficient, Finsupp.single_apply,eq_comm]
  · intro j _ ne
    simp [actualOutputCoefficient, Finsupp.single_apply,Ne.symm ne]
  · simp

theorem form_self (x : Ext) : form x x = (sizeSq x : ℂ) := by
  simp only [form, sizeSq, Complex.ofReal_sum]
  exact Finset.sum_congr rfl fun _ _ => by rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]

theorem sizeSq_nn (x : Ext) : 0 ≤ sizeSq x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

end
end XuGap.SignedRows
#print axioms XuGap.SignedRows.form
#print axioms XuGap.SignedRows.sizeSq
#print axioms XuGap.SignedRows.form_swap
#print axioms XuGap.SignedRows.form_add
#print axioms XuGap.SignedRows.form_smul
#print axioms XuGap.SignedRows.form_first
#print axioms XuGap.SignedRows.form_sum
#print axioms XuGap.SignedRows.form_basis
#print axioms XuGap.SignedRows.form_self
#print axioms XuGap.SignedRows.sizeSq_nn
