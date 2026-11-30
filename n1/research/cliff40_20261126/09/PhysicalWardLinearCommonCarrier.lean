import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
namespace Cliff40PhysicalWardLinearCommonCarrier

-- If the scalar symmetric SU2 contribution has zero pairing with a
-- traceless generator, the actual force is its skew-curvature pairing.
theorem force_skew (trP trInv : ℝ) (h : trP + trInv = 0) :
    -2*trP = -(trP-trInv) := by linarith

theorem endpoint_negative (trP trInv : ℝ) (h : trP + trInv = 0) :
    2*trP = trP-trInv := by linarith

theorem mean_diff {R : Type*} [Ring R] (L L0 K K0 : R) :
    L*K-L0*K0=L*(K-K0)+(L-L0)*K0 := by noncomm_ring

theorem linearized_mean_diff {R : Type*} [Ring R] (L K dL dK barK : R) :
    L*K+dL*K+L*dK-L*barK=L*(K+dK-barK)+dL*K := by noncomm_ring

-- The same original odd source is present on both even amplitudes.
-- The cross product vanishes, so splitting does not generate a new tag.
theorem same_tag_split {R : Type*} [Ring R] (x y : R) (h : x*y=0) :
    (1+x)*(1+y)=1+x+y := by
  calc
    _ = 1+x+y+x*y := by noncomm_ring
    _ = _ := by rw [h,add_zero]

theorem two_small_factors (a b t C D : ℝ) (_ha:0≤a) (hb:0≤b)
    (ht:0≤t) (hC:0≤C) (ha':a≤C*t) (hb':b≤D*t) : a*b≤C*D*t^2 := by
  calc
    a*b ≤ (C*t)*b := mul_le_mul_of_nonneg_right ha' hb
    _ ≤ (C*t)*(D*t) := mul_le_mul_of_nonneg_left hb' (mul_nonneg hC ht)
    _ = _ := by ring

#print axioms force_skew
#print axioms endpoint_negative
#print axioms mean_diff
#print axioms linearized_mean_diff
#print axioms same_tag_split
#print axioms two_small_factors
end Cliff40PhysicalWardLinearCommonCarrier
