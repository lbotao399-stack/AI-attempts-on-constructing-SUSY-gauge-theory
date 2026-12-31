import ChargeLimit.TimeReflection
import ChargeLimit.MoveTimes

/-! The affine time action on one Schwartz letter, with density.
Reflection changes the signs of both affine parameters. -/
noncomputable section
open Paper Set
open scoped ComplexConjugate
namespace ChargeLimit.Reflection
open Tubes
variable {r : ℝ} {f : Test}

def dilateTime (r : ℝ) : X →ₗ[ℝ] X where
  toFun x := WithLp.toLp 2 fun μ => if μ = 3 then -r*x 3 else x μ
  map_add' x y := by
    ext μ
    by_cases h : μ = 3 <;> simp [h,mul_add]
  map_smul' a x := by
    ext μ
    by_cases h : μ = 3 <;> simp [h]
    ring

def shift (t : ℝ) : X := WithLp.toLp 2 fun μ => if μ = 3 then t else 0
def send (t r : ℝ) (x : X) := shift t + dilateTime r x
def undo (t r : ℝ) (y : X) := dilateTime r⁻¹ (y - shift t)

lemma send_time (t r : ℝ) (x : X) : send t r x 3 = t - r*x 3 := by
  simp [send,shift,dilateTime,sub_eq_add_neg]

lemma dilateTime_inv (hr : r ≠ 0) (x : X) : dilateTime r⁻¹ (dilateTime r x) = x := by
  ext μ
  by_cases h : μ = 3 <;> simp [dilateTime,h,hr]

lemma send_undo (t : ℝ) (hr : r ≠ 0) (y : X) : send t r (undo t r y) = y := by
  have h := dilateTime_inv (inv_ne_zero hr) (y - shift t)
  rw [inv_inv] at h
  rw [send,undo,h,add_sub_cancel]

lemma undo_send (t : ℝ) (hr : r ≠ 0) (x : X) : undo t r (send t r x) = x := by
  rw [undo,send,add_sub_cancel_left,dilateTime_inv hr]

lemma send_cont (t r : ℝ) : Continuous (send t r) :=
  continuous_const.add (dilateTime r).continuous_of_finiteDimensional

def jacobian (r : ℝ) : ℝ := |(dilateTime r⁻¹).det|

lemma jacobian_neg (r : ℝ) : jacobian (-r) = jacobian r := by
  have hh : (dilateTime 1).comp (dilateTime 1) = LinearMap.id := by
    apply LinearMap.ext
    intro x
    simpa using dilateTime_inv one_ne_zero x
  have h : |(dilateTime 1).det| = 1 := by
    apply (sq_eq_sq₀ (abs_nonneg _) zero_le_one).mp
    rw [sq_abs,pow_two,← LinearMap.det_comp,hh,LinearMap.det_id,one_pow]
  have he : dilateTime (-r)⁻¹ = (dilateTime 1).comp (dilateTime r⁻¹) := by
    ext x μ
    by_cases hm : μ = 3 <;> simp [dilateTime,hm]
  rw [jacobian,he,LinearMap.det_comp,abs_mul,h,one_mul,jacobian]

def rescale (hr : r ≠ 0) : X ≃L[ℝ] X :=
  LinearEquiv.toContinuousLinearEquiv
    { dilateTime r⁻¹ with
      invFun := dilateTime r
      left_inv := fun x => by simpa using dilateTime_inv (inv_ne_zero hr) x
      right_inv := dilateTime_inv hr }

def push (t r : ℝ) (f : Test) : Test :=
  if hr : r ≠ 0 then (jacobian r : ℂ) • shiftBy (shift t)
    (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (rescale hr) f)
  else 0

lemma push_apply (t : ℝ) (hr : r ≠ 0) (f : Test) (y : X) :
    push t r f y = jacobian r * f (undo t r y) := by
  rw [push,dif_pos hr]
  rfl

lemma push_support (t : ℝ) (hr : r ≠ 0) (hf : HasCompactSupport (⇑f)) :
    tsupport (push t r f) ⊆ send t r '' tsupport f := by
  apply closure_minimal _ (hf.image (send_cont t r)).isClosed
  intro y hy
  refine ⟨undo t r y,subset_tsupport f ?_,send_undo t hr y⟩
  intro h
  exact hy (by rw [push_apply t hr,h,mul_zero])

lemma push_compact (t : ℝ) (hr : r ≠ 0) (hf : HasCompactSupport (⇑f)) :
    HasCompactSupport (⇑(push t r f)) :=
  (hf.image (send_cont t r)).of_isClosed_subset (isClosed_tsupport _) (push_support t hr hf)

lemma reflect_push (t : ℝ) (hr : r ≠ 0) (f : Test) :
    reflect (push t r f) = push (-t) (-r) (mirror f) := by
  ext x
  have h : undo t r (theta x) = undo (-t) (-r) x := by
    change undo t r (reverseTime x) = _
    ext μ
    by_cases hm : μ = 3 <;> simp [undo,dilateTime,reverseTime,shift,hm]
    ring
  rw [reflect_apply,push_apply t hr,push_apply _ (neg_ne_zero.mpr hr),
    jacobian_neg,h,map_mul,Complex.conj_ofReal]
  rfl

end ChargeLimit.Reflection
