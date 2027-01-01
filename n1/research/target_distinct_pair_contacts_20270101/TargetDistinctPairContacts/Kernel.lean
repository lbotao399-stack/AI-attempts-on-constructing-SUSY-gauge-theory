import TargetDistinctPairContacts.Projection

/-! A zero of a switched matrix at any 0 ≤ t < 1 can only arise from a vector vanishing on all switched rows. -/

namespace TargetDistinctPairContacts
open YM.CF Filter
open Paper hiding factors
open scoped Matrix.Norms.L2Operator Topology
noncomputable section
open YM.Lattice YM.CF.Lat
attribute [local instance] opCStarAlgebra
variable {N : ℕ+}
open TargetCenteredSusceptibility hiding price
open TargetMassCoefficients MeasureTheory
open DoubledMassTarget DoubledMassNativePhase DoubledMassNativeJets
open DoubledMassNativeIntegrability
open scoped Real
variable {c : SU2 → ℝ}
open Matrix
open DoubledMassNativeReparam TargetWardResponse
open DoubledMassJet
open scoped ComplexOrder
open TargetBilinearContacts
open TargetLocalPairMass
def selected (l : List (Slot N)) (i : Component N) : Prop :=
  ((pairs N).symm i).1 ∈ l

theorem kernel_rows (D : FieldOp N) (l : List (Slot N)) (t : ℝ)
    (v : Component N → ℂ) :
    switched D l t *ᵥ v = 0 ↔
    ∀ i, (selected l i → v i = (t : ℂ) * (D *ᵥ v) i) ∧
         (¬ selected l i → (D *ᵥ v) i = 0) := by
  rw [switched, Matrix.add_mulVec,← Matrix.mulVec_mulVec, funext_iff]
  apply forall_congr'
  intro i
  rw [Pi.add_apply,gate, mulVec_diagonal, slotMass,mulVec_diagonal]
  by_cases h : ((pairs N).symm i).1 ∈ l
  · simp [switches,selected,h,neg_add_eq_zero]
    exact eq_comm
  · simp [switches,selected,h]

theorem selected_contraction {x y : ℂ} {t : ℝ} (r : t < 1)
    (e : x = (t : ℂ) * ((1/2 : ℝ) • (x+y))) :
    Complex.normSq x ≤ Complex.normSq y ∧
    (Complex.normSq x = Complex.normSq y → x = 0 ∧ y = 0) := by
  have m : ((2-t : ℝ) : ℂ) * x = (t : ℂ)*y := by
    rw [Complex.real_smul] at e
    push_cast at e ⊢
    linear_combination 2 * e
  have u := congrArg Complex.normSq m
  rw [map_mul,map_mul, Complex.normSq_ofReal,Complex.normSq_ofReal] at u
  have f : t * t < (2-t)*(2-t) := by nlinarith
  have a := Complex.normSq_nonneg x
  have b := Complex.normSq_nonneg y
  constructor
  · by_contra! k
    exact (lt_of_le_of_lt (mul_le_mul_of_nonneg_left k.le (mul_self_nonneg t))
      (mul_lt_mul_of_pos_right f (b.trans_lt k))).ne u.symm
  · intro eq
    by_cases h : x = 0
    · exact ⟨h,Complex.normSq_eq_zero.mp (eq.symm.trans (by simp [h]))⟩
    rw [← eq] at u
    exact False.elim ((mul_lt_mul_of_pos_right f (lt_of_le_of_ne a
      (Ne.symm (mt Complex.normSq_eq_zero.mp h)))).ne u.symm)

end
end TargetDistinctPairContacts

#print axioms TargetDistinctPairContacts.selected
#print axioms TargetDistinctPairContacts.kernel_rows
#print axioms TargetDistinctPairContacts.selected_contraction
