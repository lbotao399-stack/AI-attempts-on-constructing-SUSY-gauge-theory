import XuGap.DoubleBra
import XuGap.ExteriorParity

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Finset XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.OriginalMeasure.Occupied

/-!
# The parity twist on the second copy

Both copies act on the same pair of bra arguments. Twisting the
first argument in each second-copy operation supplies the mixed sign.
-/

variable {I : Type}

def other : Acting I →ₗ[ℂ] OnTwins I :=
  (LinearMap.mulLeft ℂ (left parity)).comp right

theorem other_apply (T : Acting I) (F : Twins I) (a b : Bra I) :
    other T F a b = F (parity a) (T b) := rfl

theorem other_other (S T : Acting I) (F : Twins I) (a b : Bra I) :
    (other S * other T) F a b = F a (T (S b)) := by
  rw [Module.End.mul_apply,other_apply,other_apply,parity_parity]

theorem mixed_anti (S T : Acting I) (h : ∀ a, parity (S a) = -S (parity a)) :
    left S * other T + other T * left S = 0 := by
  apply twin_ext
  intro F a b
  simp only [Module.End.mul_apply,LinearMap.add_apply,left_apply,other_apply,h,
    map_neg,LinearMap.neg_apply,neg_add_cancel,LinearMap.zero_apply]

theorem left_anti (S T : Acting I) (c : ℂ)
    (h : ∀ a, T (S a) + S (T a) = c • a) :
    left S * left T + left T * left S = c • (1 : OnTwins I) := by
  apply twin_ext
  intro F a b
  simp only [Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,left_apply,
    LinearMap.smul_apply]
  rw [← LinearMap.add_apply,← map_add,h,map_smul,LinearMap.smul_apply]

theorem other_anti (S T : Acting I) (c : ℂ)
    (h : ∀ a, T (S a) + S (T a) = c • a) :
    other S * other T + other T * other S = c • (1 : OnTwins I) := by
  apply twin_ext
  intro F a b
  simp only [Module.End.one_apply,LinearMap.add_apply,other_other,LinearMap.smul_apply]
  rw [← map_add,h,map_smul]

#print axioms XuGap.OriginalMeasure.Occupied.other_apply
#print axioms XuGap.OriginalMeasure.Occupied.other_other
#print axioms XuGap.OriginalMeasure.Occupied.mixed_anti
#print axioms XuGap.OriginalMeasure.Occupied.left_anti
#print axioms XuGap.OriginalMeasure.Occupied.other_anti

end XuGap.OriginalMeasure.Occupied
