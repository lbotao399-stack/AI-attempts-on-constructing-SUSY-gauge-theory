import ActualPairedKetError
import ActualPairCeiling
import PairProductError
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! Whole-ket norm is NOT automatically the marked local comparison norm.
Every one-changed-pair ket has nonzero weight, and these mutually
orthogonal directions give an actual lower bound. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace Step18Aux.Heat
open scoped BigOperators Topology
open Filter ActualHeatPairCoefficient432
variable {J : Type*} [Fintype J] [DecidableEq J]

def oneFlip (lam : J→ℝ) (j:J) : Pattern J :=
  Function.update (positivePattern lam) j (!(positivePattern lam j))

theorem oneFlip_ne_reference (lam : J→ℝ) (j:J) :
    oneFlip lam j≠positivePattern lam := by
  intro h
  have hh:=congrFun h j
  simp [oneFlip] at hh

theorem oneFlip_injective (lam : J→ℝ) : Function.Injective (oneFlip lam) := by
  intro j k h
  by_contra hj
  have hh:=congrFun h j
  rw [oneFlip,oneFlip,Function.update_self,Function.update_of_ne hj] at hh
  cases positivePattern lam j <;> simp at hh

theorem oneFlip_mismatch (lam : J→ℝ) (j:J) :
    mismatch lam (oneFlip lam j)=2*|lam j| := by
  unfold mismatch
  rw [Finset.sum_eq_single j]
  · simp [oneFlip,positivePattern]
  · intro k _ hk
    simp [oneFlip,Function.update_of_ne hk,positivePattern]
  · simp

theorem oneFlip_error_sq (lam:J→ℝ) (u:ℝ) (j:J) :
    ‖(extractedHeat lam u-occupiedKet lam) (oneFlip lam j)‖^2=
      Real.exp (-4*u*|lam j|) := by
  rw [coordinate_error_eq,if_neg (oneFlip_ne_reference lam j),sub_zero,oneFlip_mismatch,
    ←Real.exp_nat_mul]
  congr 1
  ring

/-- Exact actual method-level lower bound for the total Hilbert ket norm
using just the mutually orthogonal one-changed-pair directions. -/
theorem whole_ket_lower (lam:J→ℝ) {u B:ℝ} (hu:0≤u) (hB:∀ j,|lam j|≤B) :
    (Fintype.card J:ℝ)*Real.exp (-4*u*B) ≤
      ‖extractedHeat lam u-occupiedKet lam‖^2 := by
  classical
  rw [EuclideanSpace.norm_sq_eq]
  calc
    _ = ∑ _j:J, Real.exp (-4*u*B) := by simp [mul_comm]
    _ ≤ ∑ j:J, ‖(extractedHeat lam u-occupiedKet lam) (oneFlip lam j)‖^2 := by
      apply Finset.sum_le_sum
      intro j _
      rw [oneFlip_error_sq]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (hB j) (by linarith))
    _ = ∑ o∈Finset.univ.image (oneFlip lam),
        ‖(extractedHeat lam u-occupiedKet lam) o‖^2 := by
      rw [Finset.sum_image]
      exact (oneFlip_injective lam).injOn
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun _ _ _=>sq_nonneg _)

theorem actual_whole_ket_lower {N : ℕ+} {U:Paper.GaugeField (N*2)}
    (h:Paper.Regular (Paper.fermionLinks U)) {u:ℝ} (hu:0≤u) :
    (6*N.val^4:ℝ)*Real.exp (-52*u)≤
      ‖extractedHeat (actualLam h) u-occupiedKet (actualLam h)‖^2 := by
  have hh := whole_ket_lower (actualLam h) hu (actual_lam_ceiling h)
  rw [actual_pair_count h,show -4*u*13= -52*u by ring] at hh
  exact_mod_cast hh

theorem actual_paired_product_error {N : ℕ+} {U:Paper.GaugeField (N*2)}
    (h:Paper.Regular (Paper.fermionLinks U)) {u:ℝ} (hu:0≤u) :
    ‖extractedHeat (actualLam h) u-occupiedKet (actualLam h)‖≤
      Real.exp ((6*N.val^4:ℝ)*Real.exp (-u))-1 := by
  have hh := exponential_paired_error (actualLam h) hu (actual_lam_gap h)
  rw [actual_pair_count h,show -2*u*(1/2:ℝ)= -u by ring] at hh
  exact_mod_cast hh

#print axioms oneFlip_injective
#print axioms oneFlip_mismatch
#print axioms whole_ket_lower
#print axioms actual_whole_ket_lower
#print axioms actual_paired_product_error
end Step18Aux.Heat
