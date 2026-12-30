import OriginalActualFramePhysicalPullback851
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Sqrt

set_option maxRecDepth 8000
set_option maxHeartbeats 700000
namespace XuGap.ActualNativeMeanNormalization851
open ActualFiniteSU2OverlapU01 ActualFrameAnalyticObjective851
open scoped Matrix
noncomputable section
local instance : NormedRing Mat2 := Matrix.linftyOpNormedRing
local instance : NormedAlgebra ℝ Mat2 := Matrix.linftyOpNormedAlgebra

/-- The literal original positive quaternion sample mean radius. -/
def radius (M:Mat2):ℝ := Real.sqrt (realTraceCLM (M*star M)/2)
def normalize (M:Mat2):Mat2 := (radius M)⁻¹ • M

/-- Exact derivative of the actual mean radius, holding the genuine
physical sample weighted matrix derivative. -/
theorem radius_hasDerivAt (M:ℝ→Mat2) (dM:Mat2) (h:HasDerivAt M dM 0)
    (hr:0<realTraceCLM (M 0*star (M 0))/2) :
    HasDerivAt (fun t=>radius (M t))
      ((realTraceCLM (dM*star (M 0)+M 0*star dM)/2)/
        (2*radius (M 0))) 0 := by
  have h2 := (realTraceCLM.hasFDerivAt.comp_hasDerivAt (0:ℝ) (h.mul h.star)).div_const 2
  exact h2.sqrt (ne_of_gt hr)

def radialRate (M dM:Mat2):ℝ :=
  (realTraceCLM (dM*star M+M*star dM)/2)/(2*radius M)

def normalizedTangent (M dM:Mat2):Mat2 :=
  (-(radialRate M dM)/(radius M)^2) • M+(radius M)⁻¹ • dM

theorem normalize_hasDerivAt (M:ℝ→Mat2) (dM:Mat2) (h:HasDerivAt M dM 0)
    (hr:0<realTraceCLM (M 0*star (M 0))/2) :
    HasDerivAt (fun t=>normalize (M t)) (normalizedTangent (M 0) dM) 0 := by
  have hR:radius (M 0)≠0:=ne_of_gt (Real.sqrt_pos.2 hr)
  have h1:=radius_hasDerivAt M dM h hr
  simpa [normalize,normalizedTangent,radialRate,add_comm,neg_div] using (h1.inv hR).smul h

/-- Literal skew projection in the original noise derivative. -/
def skewMat (M:Mat2):Mat2 := (1/2:ℝ) • (M-star M)

/-- Normalization radial derivative is pure real scalar in the
right-trivialized tangent; skew read removes it exactly. This is
the actual derivative coefficient entering original (10.15). -/
theorem normalizedTangent_skew (M dM Q:Mat2) (R D:ℝ)
    (hM:M=R • Q) (hQ:Q*star Q=1) :
    skewMat (((-D/R^2) • M+R⁻¹ • dM)*star Q)=
      R⁻¹ • skewMat (dM*star Q) := by
  have h1 : M*star Q=R • (1:Mat2):=by rw [hM,Matrix.smul_mul,hQ]
  unfold skewMat
  rw [Matrix.add_mul,Matrix.smul_mul,Matrix.smul_mul,h1]
  simp only [star_add,star_smul,star_trivial,star_one]
  module

end
end XuGap.ActualNativeMeanNormalization851
#print axioms XuGap.ActualNativeMeanNormalization851.radius_hasDerivAt
#print axioms XuGap.ActualNativeMeanNormalization851.normalize_hasDerivAt
#print axioms XuGap.ActualNativeMeanNormalization851.normalizedTangent_skew
