import XuGap.OverlapIndex
import XuGap.ExponentialAction

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Finset XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.OriginalMeasure

/-!
# Exact preservation of the finite Majorana action at zero bare mass
-/

variable {n : ℕ}

theorem skewJ_transpose {n : ℕ} : (-liftSpin (n := n) spinJ)ᵀ = liftSpin spinJ := by
  have t := skew_form (1 : Op n) (star_one _) (slotSwap n).fixed_one
  ext i j
  simpa only [mul_one,Matrix.transpose_apply,Matrix.neg_apply,neg_neg] using t i j

theorem transpose_J (T : Op n) (ht : star T = T) (hf : (slotSwap n).fixed T) :
    Tᵀ * (-liftSpin spinJ) = -liftSpin spinJ * T := by
  have h : (-liftSpin spinJ * T)ᵀ = -(-liftSpin spinJ * T) := by
    ext i j
    exact skew_form T ht hf i j
  rw [Matrix.transpose_mul,skewJ_transpose,neg_mul,neg_neg] at h
  rw [mul_neg,h,neg_mul]

variable [NeZero n] (U : Config n)

theorem massless_form : majoranaMatrix U masslessTuning = -liftSpin spinJ * hermD U := by
  rw [majorana_factor,massive_zero,hermD]

def rotation (c : ℂ) : Op n := NormedSpace.exp ℂ (c • axialQ U)

variable (β : ℝ) (ha : gaugeDensity β U ≠ 0)
include ha

theorem infinitesimal_axial :
    (axialQ U)ᵀ * majoranaMatrix U masslessTuning +
      majoranaMatrix U masslessTuning * axialQ U = 0 := by
  rw [massless_form,← mul_assoc,transpose_J _ (axial_star U β ha) (axial_fixed U β ha),
    mul_assoc,mul_assoc,← mul_add, (actual_axial U β ha).anti,add_neg_cancel,mul_zero]

theorem rotation_invariance (c : ℂ) :
    (rotation U c)ᵀ * majoranaMatrix U masslessTuning * rotation U c =
      majoranaMatrix U masslessTuning := by
  apply preserve_exp
  rw [Matrix.transpose_smul,Algebra.smul_mul_assoc,Algebra.mul_smul_comm,← smul_add,
    infinitesimal_axial U β ha,smul_zero]

#print axioms XuGap.OriginalMeasure.skewJ_transpose
#print axioms XuGap.OriginalMeasure.transpose_J
#print axioms XuGap.OriginalMeasure.massless_form
#print axioms XuGap.OriginalMeasure.infinitesimal_axial
#print axioms XuGap.OriginalMeasure.rotation_invariance

end XuGap.OriginalMeasure
