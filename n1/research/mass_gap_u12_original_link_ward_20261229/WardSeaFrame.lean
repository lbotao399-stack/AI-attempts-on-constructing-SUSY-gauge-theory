import XuGap.WardMatrix
import XuGap.CenteredAction
import XuGap.ExteriorEquation

/-!
# The actual sea equation in right exterior coordinates

In this realization the centered contact belongs to the creation
operator. It cancels the extra removal in a measured entry and
completes the charge row of the equation. No inverse or mass bound
is needed for this statement.
-/

noncomputable section
open scoped Matrix
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure XuGap.OriginalMeasure.Occupied
namespace XuGap.Measured.Sea

def fieldFrame (n : ℕ) : Frame ℂ (Test (Slot n)) (Bra (Slot n)) where
  k := chargePair charge
  skew := chargePair_skew charge_transpose
  add := chargePair_add charge
  C := centered charge
  A v := remove (v ᵥ* charge)
  cc := centered_anti charge_transpose
  aa u v := remove_anti (u ᵥ* charge) (v ᵥ* charge)
  ac u v := remove_centered charge (v ᵥ* charge) u

variable {n : ℕ} {I : Type} (f r : I → Test (Slot n))

theorem entry_apply (i : I) (x : Bra (Slot n)) :
    (fieldFrame n).entry f r i x = -raw (r i) x + remove (f i ᵥ* charge) x := by
  change -centered charge (r i) x + remove ((f i + r i) ᵥ* charge) x = _
  rw [centered_apply,Matrix.add_vecMul,map_add,LinearMap.add_apply]
  abel

theorem equation_apply (g h : Test (Slot n)) (x : Bra (Slot n)) :
    (fieldFrame n).equation g h x = raw h x + remove (g ᵥ* charge) x := by
  change centered charge h x + remove ((g-h) ᵥ* charge) x = _
  rw [centered_apply,Matrix.sub_vecMul,map_sub,LinearMap.sub_apply]
  abel

variable [NeZero n] (U : Config n) {β : ℝ} (ha : gaugeDensity β U ≠ 0) (m : ℝ)

include ha

theorem sea_equation (g : Test (Slot n)) (x : Bra (Slot n)) :
    fieldKet U m ((fieldFrame n).equation g (g ᵥ* massive U m) x) = 0 := by
  have h := field_contract (m := m) ha (g ᵥ* charge) x
  rw [majoranaMatrix,Matrix.vecMul_vecMul,← mul_assoc,charge_square,neg_mul,one_mul,
    Matrix.vecMul_neg,map_neg,LinearMap.neg_apply,map_neg] at h
  rw [equation_apply,map_add,← h,add_neg_cancel]

#print axioms XuGap.Measured.Sea.fieldFrame
#print axioms XuGap.Measured.Sea.entry_apply
#print axioms XuGap.Measured.Sea.equation_apply
#print axioms XuGap.Measured.Sea.sea_equation

end XuGap.Measured.Sea
