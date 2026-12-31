import ChargeLimit.AffineTime
import ChargeLimit.PacketSchwartz

/-! Exact joint change of variables for an independent affine
time substitution in every slot, including arity zero. -/
noncomputable section
open Paper MeasureTheory Set
namespace ChargeLimit.Reflection
open Ordered
variable {k : ℕ} {r : Fin k → ℝ}

def sendAll (t r : Fin k → ℝ) (x : Points k) : Points k := fun i => send (t i) (r i) (x i)
def undoAll (t r : Fin k → ℝ) (y : Points k) : Points k := fun i => undo (t i) (r i) (y i)

lemma sendAll_undoAll (t : Fin k → ℝ) (hr : ∀ i, r i ≠ 0) (y : Points k) :
    sendAll t r (undoAll t r y) = y := funext fun i => send_undo _ (hr i) _

lemma undoAll_sendAll (t : Fin k → ℝ) (hr : ∀ i, r i ≠ 0) (x : Points k) :
    undoAll t r (sendAll t r x) = x := funext fun i => undo_send _ (hr i) _

def inverseLinear (r : Fin k → ℝ) : Points k →ₗ[ℝ] Points k :=
  LinearMap.pi fun i => (dilateTime (r i)⁻¹).comp (LinearMap.proj i)

lemma undoAll_deriv (t r : Fin k → ℝ) (y : Points k) :
    HasFDerivAt (undoAll t r) (inverseLinear r).toContinuousLinearMap y := by
  have h := (inverseLinear r).toContinuousLinearMap.hasFDerivAt (x:=y - fun i => shift (t i))
  exact h.comp y ((hasFDerivAt_id y).sub_const _)

lemma inverse_det (r : Fin k → ℝ) :
    |(inverseLinear r).toContinuousLinearMap.det| = ∏ i, jacobian (r i) := by
  change |(inverseLinear r).det| = _
  rw [inverseLinear,LinearMap.det_pi (fun i => dilateTime (r i)⁻¹)]
  exact map_prod (absHom : ℝ →*₀ ℝ) (fun i => (dilateTime (r i)⁻¹).det) _

def pushAll (t r : Fin k → ℝ) (f : Fin k → Test) : Fin k → Test :=
  fun i => push (t i) (r i) (f i)

lemma packet_push (t : Fin k → ℝ) (hr : ∀ i, r i ≠ 0) (f : Fin k → Test) (y : Points k) :
    packet (pushAll t r f) y = ((∏ i, jacobian (r i) : ℝ) : ℂ) * packet f (undoAll t r y) := by
  simp only [packet,pushAll,push_apply _ (hr _),Finset.prod_mul_distrib,undoAll,Complex.ofReal_prod]

theorem integral_push (t : Fin k → ℝ) (hr : ∀ i, r i ≠ 0)
    (f : Fin k → Test) (A : Points k → ℂ) :
    (∫ y, packet (pushAll t r f) y * A y) = ∫ x, packet f x * A (sendAll t r x) := by
  have hl : Function.LeftInverse (sendAll t r) (undoAll t r) := sendAll_undoAll t hr
  have hs : Function.Surjective (undoAll t r) :=
    (show Function.RightInverse (sendAll t r) (undoAll t r) from undoAll_sendAll t hr).surjective
  have he := integral_image_eq_integral_abs_det_fderiv_smul volume MeasurableSet.univ
    (fun y _ => (undoAll_deriv t r y).hasFDerivWithinAt) hl.injective.injOn
    (fun x => packet f x * A (sendAll t r x))
  rw [image_univ,hs.range_eq,setIntegral_univ,setIntegral_univ] at he
  rw [he]
  simp only [packet_push t hr,sendAll_undoAll t hr,Complex.real_smul,inverse_det,mul_assoc]

end ChargeLimit.Reflection
