import ChargeLimit.IntrinsicSix

/-! The determinant is nonzero as a theorem for every qualified
index of a charged law. The result includes the absolute scale
and phase of both current coefficients relative to w. -/
noncomputable section
open Paper Filter MeasureTheory
open scoped SchwartzMap Topology InnerProductSpace
namespace ChargeLimit.Intrinsic
open Ordered Physical LatticeWard Tubes Born
variable {R : QuantumTheory} {D E : Data} {L K : Regulators} {B : TestFamily}
variable {f : Test} {n : ℕ} {α : Fin 2}
open Physical.Moment
variable {M N : Moment.Functional}
variable {a b : Six}

def Six.det (a : Six) := a.divT * a.actS - a.divS * a.actT
def Six.w (a : Six) := Real.sqrt (a.energy / a.weight).re
def Six.z (a : Six) := a.divT * (a.w:ℂ) * a.weight / a.det
def Six.y (a : Six) := -a.divS * (a.w:ℂ) * a.weight / a.det

variable {z y w : ℂ}

lemma System.cramer_z (h : System a z y w) : z * a.det = a.divT * w * a.weight := by
  unfold Six.det
  linear_combination a.divT * h.action - a.actT * h.divergence

lemma System.cramer_y (h : System a z y w) : y * a.det = -a.divS * w * a.weight := by
  unfold Six.det
  linear_combination a.actS * h.divergence - a.divS * h.action

lemma System.product (h : System a z y w) (ha : a.good) : z * a.det ≠ 0 :=
  h.cramer_z.trans_ne (mul_ne_zero (mul_ne_zero ha.1 h.nonzero) ha.2)

lemma System.invertible (h : System a z y w) (ha : a.good) : a.det ≠ 0 :=
  right_ne_zero_of_mul (h.product ha)

lemma System.leading (h : System a z y w) (ha : a.good) : z ≠ 0 :=
  left_ne_zero_of_mul (h.product ha)

lemma System.norm (h : System a z y w) (ha : a.good) : a.w = ‖w‖ := by
  rw [Six.w,h.energy,mul_div_cancel_right₀ _ ha.2,← Complex.ofReal_pow,
    Complex.ofReal_re,Real.sqrt_sq (norm_nonneg _)]

lemma System.pos (h : System a z y w) (ha : a.good) : 0 < a.w :=
  (h.norm ha).symm ▸ norm_pos_iff.mpr h.nonzero

lemma System.decode_z (h : System a z y w) (ha : a.good) : a.z = Ordered.phase w * z := by
  rw [Six.z,div_eq_iff (h.invertible ha),mul_assoc (Ordered.phase w),h.cramer_z,
    h.norm ha,← phase_mul h.nonzero]
  ring

lemma System.decode_y (h : System a z y w) (ha : a.good) : a.y = Ordered.phase w * y := by
  rw [Six.y,div_eq_iff (h.invertible ha),mul_assoc (Ordered.phase w),h.cramer_y,
    h.norm ha,← phase_mul h.nonzero]
  ring

end ChargeLimit.Intrinsic
