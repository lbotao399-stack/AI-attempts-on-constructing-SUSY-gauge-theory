import XuGap.NativeActualEucField947
namespace XuGap.NativeGWActualInterpUpper947
noncomputable section
open scoped Matrix BigOperators InnerProductSpace
open XuGap.NativeActualEucFieldCore947 XuGap.NativeActualEucField947
open XuGap.NativeReflectedGrid947 XuGap.NativeReflectedTransportedBand947
open XuGap.NativeActualBandFieldApply947
open XuGap.ActualNativeQColor XuGap.ActualNativeSpinColorLift
open XuGap.ActualNativeTorusWeight XuGap.ActualMagneticSignedPaths XuGap.ActualNativePhysicalSignPath
open XuGap.ActualNativePhysicalSignMatrix XuGap.ActualNativeHalfOverlapComparator

def bandFieldNorm (n:ℕ) [NeZero n] (k:ℕ) (V:ActualNativeTorusWeight.Site n → ActualMagneticSignedPaths.Step → ActualNativePhysicalSignPath.ColorMat)
    (v:PiLp 2 (fun _:Grid n=>ActualNativeQColor.SC)):ℝ:=
  Real.sqrt (∑ x:Grid n,‖nativeTransportedApply k (fun r y=>matrixOrderTransport n V y r) (fun x=>v x) x‖^2)

theorem bandFieldNorm_eq (n:ℕ) [NeZero n] (k:ℕ) (V:ActualNativeTorusWeight.Site n → ActualMagneticSignedPaths.Step → ActualNativePhysicalSignPath.ColorMat)
    (hV:∀ x a,‖(colorLift (V x a):FieldOp)‖≤1)
    (v:PiLp 2 (fun _:Grid n=>ActualNativeQColor.SC)):
    bandFieldNorm n k V v=‖Matrix.toEuclideanLin (bandMatrix n k V) (fieldHilbertEuc n v)‖:=by
  unfold bandFieldNorm
  rw [fieldHilbertEuc_apply,←fieldEuc_band_mass k V hV]
  exact Real.sqrt_sq (norm_nonneg _)


end
end XuGap.NativeGWActualInterpUpper947
#print axioms XuGap.NativeGWActualInterpUpper947.bandFieldNorm_eq
