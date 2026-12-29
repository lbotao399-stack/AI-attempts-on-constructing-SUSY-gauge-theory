import XuGap.OriginalU05FluxNearRadial851
namespace XuGap.NativeSchwartz
theorem originalU05FluxNearSign851 (R s ε C fNear fFar fTotal : ℝ)
    (hR : 1 ≤ R) (hs : 0 < s) (hs1 : s ≤ 1) (he : 0 ≤ ε) (hC : 0 ≤ C)
    (hpair : fTotal = fNear+fFar) (hneg : fTotal ≤ 0)
    (hnear : |fNear| ≤ C*R^(-2:ℝ)*(∫ r in (0:ℝ)..1, r^3/(s^2+r^2)^((7+ε)/2:ℝ))) :
    fFar ≤ (2*C)*R^(-2:ℝ)*s^(-3-ε:ℝ) := by
  have hRpos : 0 < R := by linarith
  calc
    fFar ≤ -fNear := by linarith
    _ ≤ |fNear| := neg_le_abs _
    _ ≤ C*R^(-2:ℝ)*(∫ r in (0:ℝ)..1, r^3/(s^2+r^2)^((7+ε)/2:ℝ)) := hnear
    _ ≤ C*R^(-2:ℝ)*(2*s^(-3-ε:ℝ)) :=
      mul_le_mul_of_nonneg_left (originalU05FluxNearRadial851 s ε hs hs1 he)
        (mul_nonneg hC (Real.rpow_nonneg hRpos.le _))
    _ = _ := by ring
#print axioms originalU05FluxNearSign851
end XuGap.NativeSchwartz
