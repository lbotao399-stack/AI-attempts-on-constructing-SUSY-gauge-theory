import SectorGap.CurrentTolerance

/-!
# Cost along a single transported column

Even the norm of the accumulated matrix may be arbitrarily large
in a transverse direction. Only its value on the current being
measured is tested. The column lift may lose up to half of the
starting column in norm.
-/

noncomputable section
open ChargeCalibration
namespace SectorGap.FiniteCell

structure Cost where
  free : Free
  initial : ℝ
  budget : ℝ
  cap : ℝ
  hi : 0 < initial
  hb : 0 < budget
  hc : 0 ≤ cap

def Cost.floor (d : Cost) := d.free.c * d.initial / (16*d.budget)

theorem Cost.pos (d : Cost) : 0 < d.floor :=
  div_pos (mul_pos d.free.hc d.hi) (mul_pos (by norm_num) d.hb)

structure Column (d : Cost) (W : ℝ) (p : Frame) (w : Direction) where
  start : Frame
  dir : Direction
  H : Transfer
  scale : ℝ
  pos : 0 < scale
  mesh : start.r = scale * p.r
  base : d.initial ≤ size start
  residual : ‖column start dir - Real.sqrt scale • H (column p w)‖ ≤ start.Λ/2
  joint : ‖H (vector w)‖^2 * (p.S^2 * p.h^2) ≤ d.budget * W

variable {d : Cost} {W : ℝ} {p : Frame} {w : Direction} {v : Readings} {a : ℝ}

theorem Column.estimate (C : Column d W p w) :
    d.initial ≤ 4 * ‖C.H (vector w)‖^2 * size p := by
  have h := norm_sub_norm_le (column C.start C.dir) (Real.sqrt C.scale • C.H (column p w))
  have t : C.start.Λ/2 ≤ Real.sqrt C.scale * (p.Λ * ‖C.H (vector w)‖) := by
    have e := h.trans C.residual
    rw [column_norm,norm_smul,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)] at e
    have s : ‖C.H (column p w)‖ = p.Λ * ‖C.H (vector w)‖ := by
      have a : C.H (p.Λ • vector w) = p.Λ • C.H (vector w) :=
        (C.H.restrictScalars ℝ).map_smul _ _
      rw [column,a,norm_smul,Real.norm_eq_abs,abs_of_pos p.hΛ]
    rw [s] at e
    linarith
  have sq := pow_le_pow_left₀ (half_pos C.start.hΛ).le t 2
  rw [mul_pow,mul_pow,Real.sq_sqrt C.pos.le] at sq
  refine C.base.trans ?_
  rw [size,size,C.mesh,← mul_div_assoc,div_le_div_iff₀ (mul_pos C.pos p.hr) p.hr]
  linarith only [mul_le_mul_of_nonneg_right sq p.hr.le]

theorem Column.pay (C : Column d W p w) : d.initial ≤ 4 * gain p * (d.budget * W) := by
  have g := gain_pos p
  refine C.estimate.trans ?_
  rw [size_gain]
  exact le_trans (le_of_eq (by ring :
    4 * ‖C.H (vector w)‖^2 * (gain p * (p.S^2 * p.h^2)) =
      4 * gain p * (‖C.H (vector w)‖^2 * (p.S^2 * p.h^2))))
    (mul_le_mul_of_nonneg_left C.joint (by positivity))

theorem Column.floor (C : Column d W p w) (t : Measured d.free p w v a) :
    d.floor ≤ a * W := by
  have z : 0 ≤ W := nonneg_of_mul_nonneg_right ((by positivity :
      0 ≤ ‖C.H (vector w)‖^2 * (p.S^2 * p.h^2)).trans C.joint) d.hb
  rw [Cost.floor,div_le_iff₀ (mul_pos (by norm_num) d.hb)]
  have u := mul_le_mul_of_nonneg_left C.pay d.free.hc.le
  have r := mul_le_mul_of_nonneg_right t.calibration.2.2.2 (mul_nonneg d.hb.le z)
  linarith only [u,r]

end SectorGap.FiniteCell

#print axioms SectorGap.FiniteCell.Cost.pos
#print axioms SectorGap.FiniteCell.Column.estimate
#print axioms SectorGap.FiniteCell.Column.pay
#print axioms SectorGap.FiniteCell.Column.floor
