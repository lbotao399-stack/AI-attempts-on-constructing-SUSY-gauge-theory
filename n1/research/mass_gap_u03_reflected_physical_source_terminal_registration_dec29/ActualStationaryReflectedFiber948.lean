import NativeFrame
import XuGap.ActualNativeColorMatrix

/-! Original physical site-fiber chart: same unitary as NativeSlots,
lifted to the actual pretransport block coefficients. No new COp
or changed cost bound. -/
noncomputable section
namespace XuGap.ActualStationaryReflectedFiber948
open scoped Matrix BigOperators
open XuGap.MagneticGrid
open XuGap.ActualNativeQColor XuGap.ActualNativeColorMatrix

theorem readFiber_surj : Function.Surjective readFiber := by
  intro u
  refine ⟨asSite.symm (fun j=>toSpin (u j)),?_⟩
  apply PiLp.ext
  intro j
  rw [readFiber_at]
  change fromSpin (toSpin (u j))=u j
  exact (LinearIsometryEquiv.ofSurjective toSpin spin_surjective).symm_apply_apply _

def R : Fiber ≃ₗᵢ[ℂ] Fiber := LinearIsometryEquiv.ofSurjective readFiber readFiber_surj

def fiberPush (A:COp):COp:=
  R.toLinearIsometry.toContinuousLinearMap.comp (A.comp R.symm.toLinearIsometry.toContinuousLinearMap)

theorem fiberPush_apply (A:COp) (u:SC):fiberPush A u=R (A (R.symm u)):=rfl

theorem fiberPush_le (A:COp):‖fiberPush A‖≤‖A‖:=by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro u
  rw [fiberPush_apply,R.norm_map]
  simpa only [R.symm.norm_map] using A.le_opNorm (R.symm u)

theorem fiberPush_norm (A:COp):‖fiberPush A‖=‖A‖:=by
  apply le_antisymm (fiberPush_le A)
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro u
  have h:‖fiberPush A (R u)‖≤‖fiberPush A‖*‖R u‖:=(fiberPush A).le_opNorm (R u)
  rwa [fiberPush_apply,R.symm_apply_apply,R.norm_map,R.norm_map] at h

theorem fiberPush_mul (A B:COp):fiberPush (A*B)=fiberPush A*fiberPush B:=by
  ext u
  simp only [fiberPush_apply,ContinuousLinearMap.mul_apply,R.symm_apply_apply]

theorem fiberPush_one : fiberPush (1:COp)=1:=by
  ext u
  simp only [fiberPush_apply,ContinuousLinearMap.one_apply,R.apply_symm_apply]

end XuGap.ActualStationaryReflectedFiber948
end
#print axioms XuGap.ActualStationaryReflectedFiber948.readFiber_surj
#print axioms XuGap.ActualStationaryReflectedFiber948.fiberPush_le
#print axioms XuGap.ActualStationaryReflectedFiber948.fiberPush_norm
#print axioms XuGap.ActualStationaryReflectedFiber948.fiberPush_mul
#print axioms XuGap.ActualStationaryReflectedFiber948.fiberPush_one
