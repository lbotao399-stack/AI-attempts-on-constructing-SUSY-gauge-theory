import XuGap.ActualStationaryCoverSignSource948
import XuGap.ActualStationaryCoverTaylorSign948
import XuGap.ActualStationaryCoverTaylorRead948

/-! Actual held native QColor sign from true lifted CONCAT
defect and original binomial coefficients. The cover budget is
M0/(1−ρ) with ρ=loss/12, not the flattened finite weight. -/
noncomputable section
namespace XuGap.ActualStationaryCoverNativeTaylor948
open XuGap.MagneticGrid
open XuGap.ActualFiniteSU2OverlapU01 (Config)
open XuGap.ActualNativeHaarWeights XuGap.ActualNativeTorusWeight
open XuGap.ActualNativeQColor XuGap.ActualNativePhysicalSignDefect
open XuGap.ActualMagneticGraphSeries
open XuGap.ActualStationaryCoverProduct948
open XuGap.ActualStationaryCoverTaylor948
open XuGap.ActualStationaryCoverTaylorSign948
open XuGap.ActualStationaryUnperiodizedDefect948 XuGap.ActualStationaryCoverSignSource948
variable {n:ℕ} [NeZero n]
set_option maxRecDepth 4000
set_option maxHeartbeats 1500000

def coverRho (δ:ℝ):ℝ:=8*δ*nativeMoment 2*nativeMoment 0

theorem coverRho_nonneg (δ:ℝ) (hδ:0≤δ):0≤coverRho δ:=by
  unfold coverRho
  exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hδ) (nativeMoment_nonneg 2)) (nativeMoment_nonneg 0)

theorem coverRho_lt (δ:ℝ) (_hδ:0≤δ) (hq:loss δ<1):coverRho δ<1:=by
  have hq':loss δ=12*coverRho δ:=by unfold loss coverRho;ring
  rw [hq'] at hq
  linarith

theorem coverWeight_zero:coverWeight (0:Index)=1:=by
  unfold coverWeight
  simp [indexLength]

def nativeCoverTaylor (k:ℕ) (A:Config n):Site n → Index → COp:=
  coverSignTaylor (torusShift n) (coverSign k A) (coverDefect k A) (fun j=>(signCoeff j:ℂ))

theorem native_cover_taylor_bound (k:ℕ) (A:Config n) (δ:ℝ) (hδ:0≤δ)
    (h:loops A δ) (hq:loss δ<1):
    CoverBound coverWeight (nativeCoverTaylor k A) (nativeMoment 0/(1-coverRho δ)):=by
  have hcoeff(j:ℕ):‖(signCoeff j:ℂ)‖≤1:=by
    rw [Complex.norm_real,Real.norm_eq_abs]
    exact signCoeff_abs_le j
  exact cover_sign_bound (L:=Index) (A:=COp) coverWeight coverWeight_ge coverWeight_zero coverWeight_mul
    (torusShift n) (coverSign k A) (coverDefect k A)
    (nativeMoment 0) (coverRho δ) (nativeMoment_nonneg 0) (coverRho_nonneg δ hδ)
    (coverRho_lt δ hδ hq) (actual_coverSign_bound k A) (actual_cover_defect_row k A δ hδ h) _ hcoeff

end XuGap.ActualStationaryCoverNativeTaylor948
end
#print axioms XuGap.ActualStationaryCoverNativeTaylor948.native_cover_taylor_bound
