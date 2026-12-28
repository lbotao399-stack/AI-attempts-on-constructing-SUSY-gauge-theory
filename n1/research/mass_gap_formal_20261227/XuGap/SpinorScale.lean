import XuGap.SpinorMixed
import XuGap.ShellDerivative

/-!
# Measuring lengths in units of the site separation

At rescaled energy e the original cut is e/r. Charges acquire
a factor √r and their mixed generator a factor r. This changes
neither the charge constant nor the timelike spectral projection
at the underlying physical energy.
-/
noncomputable section
open Real
open scoped InnerProductSpace ComplexConjugate
namespace XuGap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {P : ℝ → H →L[ℂ] H} {Ω : H} {r e : ℝ}

theorem scale_charge_cost (hr : 0 < r) {A : H →L[ℂ] H} (h : ‖A‖ ≤ 2*√(e/r)) :
    ‖√r • A‖ ≤ 2*√e := by
  rw [← Complex.coe_smul,norm_smul,Complex.norm_real,Real.norm_of_nonneg (sqrt_nonneg _)]
  refine (mul_le_mul_of_nonneg_left h (sqrt_nonneg _)).trans_eq ?_
  rw [mul_left_comm,← sqrt_mul hr.le,mul_div_cancel₀ _ hr.ne']

theorem scale_bracket (hr : 0 < r) {Q B L : H →L[ℂ] H}
    (h : Q * B + B * Q = (2:ℂ) • L) :
    (√r • Q) * (√r • B) + (√r • B) * (√r • Q) = (2:ℂ) • r • L := by
  rw [smul_mul_assoc,smul_mul_assoc,mul_smul_comm,mul_smul_comm,
    ← smul_add,← smul_add,smul_smul,← sq,sq_sqrt hr.le,h,smul_comm]

def EnergySpinPair.dilate (a : EnergySpinPair P Ω) (hr : 0 < r) :
    EnergySpinPair (fun e => P (e/r)) Ω where
  q e := √r • a.q (e/r)
  b e := √r • a.b (e/r)
  l e := r • a.l (e/r)
  mixed _ he := scale_bracket hr (a.mixed _ (div_pos he hr))
  bound e he := ⟨scale_charge_cost hr (a.bound _ (div_pos he hr)).1,
    scale_charge_cost hr (a.bound _ (div_pos he hr)).2⟩
  zero e he := by
    have h := a.zero _ (div_pos he hr)
    simp only [ContinuousLinearMap.smul_apply,h.1,h.2,smul_zero,and_self]
  preserve e he := by
    have h := a.preserve _ (div_pos he hr)
    constructor <;> change _ * _ = _ * _ <;>
      rw [mul_smul_comm,smul_mul_assoc] <;> first | rw [h.1.eq] | rw [h.2.eq]

theorem scale_derivative {A : Momentum → H →L[ℂ] H} {L : H →L[ℂ] H} {v : Momentum}
    (h : ∀ x, HasLineDerivAt ℝ A (translationAction L (A x)) x v)
    (r : ℝ) (x : Momentum) :
    HasLineDerivAt ℝ (fun y => A (r • y))
      (translationAction (r • L) (A (r • x))) x v := by
  have g := (h (r • x)).smul r
  have eq (B : H →L[ℂ] H) : translationAction (r • L) B = r • translationAction L B := by
    rw [translationAction,translationAction,LinearMap.smul_apply,LinearMap.smul_apply,
      gradedAction_even,gradedAction_even,smul_mul_assoc,mul_smul_comm,← smul_sub,smul_comm]
  rw [eq]
  unfold HasLineDerivAt at *
  simpa only [smul_add,smul_comm r] using g

#print axioms XuGap.scale_charge_cost
#print axioms XuGap.scale_bracket
#print axioms XuGap.scale_derivative
end XuGap
