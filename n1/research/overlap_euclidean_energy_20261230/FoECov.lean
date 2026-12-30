import FoEFrame
import FoEGen
import ConeSupport

/-!
# Transporting a positive time generator to every inertial frame
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open Complex
namespace EuclideanEnergy
variable {T : Theory}

open SUSYCone GoT.Lorentz

theorem derivative_cov (A : SL2) (v : T.U.smooth) (x : E4) :
    (T.U.gen (lorentz A x) ⟨T.U.lor A v,PoincareRep.lor_mem v.2 A⟩ : T.H) =
      T.U.lor A (T.U.gen x v) := by
  let w := T.U.lor A v
  have c : ContDiff ℝ ∞ (fun y => T.U.trans y w) := PoincareRep.lor_mem v.2 A
  have k : ContDiff ℝ ∞ (fun y => T.U.trans y v) := v.2
  have f := (c.differentiable (by simp)).differentiableAt (x := lorentz A 0) |>.hasFDerivAt
  have r := f.comp (0 : E4) (lorE A).hasFDerivAt
  have l := (((T.U.lor A).toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars
    ℝ).hasFDerivAt).comp (0 : E4) ((k.differentiable (by simp)).differentiableAt.hasFDerivAt)
  have e : (fun y => T.U.trans (lorE A y) w) = fun y => T.U.lor A (T.U.trans y v) :=
    funext fun y => (T.U.covariant A y v).symm
  rw [map_zero] at r
  change HasFDerivAt (fun y => T.U.trans (lorE A y) w) _ (0 : E4) at r
  rw [e] at r
  exact congrArg (fun M : E4 →L[ℝ] T.H => M x) (r.unique l)

theorem expectation (h : ∀ v : T.U.smooth, 0 ≤ (⟪(v : T.H),(T.U.P 0 v : T.H)⟫_ℂ).re)
    (v : T.U.smooth) : mean T v ∈ forwardCone := by
  apply all_frames
  intro A
  let w : T.U.smooth := ⟨T.U.lor A v,PoincareRep.lor_mem v.2 A⟩
  have k := h w
  have e : (T.U.gen axis w : T.H) = T.U.lor A (T.U.gen (lorentz A⁻¹ axis) v) := by
    have p := derivative_cov (T := T) A v (lorentz A⁻¹ axis)
    rwa [lorentz_mul,mul_inv_cancel,lorentz_one] at p
  have r : 0 ≤ (⟪(w : T.H),(T.U.gen axis w : T.H)⟫_ℂ).im := by
    rw [time_gen];exact k
  rw [e,show (w : T.H) = T.U.lor A v from rfl,LinearIsometryEquiv.inner_map_map,
    pairing,← mdot_lorentz A,lorentz_mul,mul_inv_cancel,lorentz_one] at r
  simpa [mdot,axis,EuclideanSpace.single_apply] using r

theorem positive : PositiveClaim := by
  intro T h
  exact SUSYCone.support GoT.Band.isClosed_forwardCone (fun v _ => expectation h v)

#print axioms EuclideanEnergy.derivative_cov
#print axioms EuclideanEnergy.expectation
#print axioms EuclideanEnergy.positive
end EuclideanEnergy
