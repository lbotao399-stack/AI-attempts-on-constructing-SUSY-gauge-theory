import XuGap.NativeActualEucLinear947
import XuGap.NativeActualEucMass947
namespace XuGap.NativeActualEucFieldCore947
noncomputable section
set_option maxHeartbeats 2000000
open scoped BigOperators Matrix
open XuGap.NativeActualFieldFlatten947
open XuGap.NativeReflectedGrid947
open XuGap.ActualNativePhysicalSignMatrix XuGap.ActualNativeHalfOverlapComparator
open XuGap.ActualNativeQColor XuGap.ActualNativeSpinColorLift

/-- Exact raw Hilbert equivalence for the actual framed sample
and interpolation vector, with NO mesh-volume normalization hidden. -/
def fieldHilbertEuc (n:ℕ) [NeZero n]:
    (PiLp 2 (fun _:Grid n=>ActualNativeQColor.SC)) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (FullIndex n) where
  toLinearEquiv:=(WithLp.linearEquiv 2 ℂ (Grid n→ActualNativeQColor.SC)).trans (fieldEucEquiv n)
  norm_map' u:=by
    change ‖fieldEuc (fun x=>u x)‖=‖u‖
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [fieldEuc_mass,PiLp.norm_sq_eq_of_L2]

theorem fieldHilbertEuc_apply {n:ℕ} [NeZero n] (u:PiLp 2 (fun _:Grid n=>ActualNativeQColor.SC)):
    fieldHilbertEuc n u=fieldEuc (fun x=>u x):=rfl

theorem fieldHilbertEuc_symm_apply {n:ℕ} [NeZero n] (u:EuclideanSpace ℂ (FullIndex n)) (x:Grid n):
    (fieldHilbertEuc n).symm u x=eucField u x:=rfl

end
end XuGap.NativeActualEucFieldCore947
#print axioms XuGap.NativeActualEucFieldCore947.fieldHilbertEuc
#print axioms XuGap.NativeActualEucFieldCore947.fieldHilbertEuc_apply
#print axioms XuGap.NativeActualEucFieldCore947.fieldHilbertEuc_symm_apply
