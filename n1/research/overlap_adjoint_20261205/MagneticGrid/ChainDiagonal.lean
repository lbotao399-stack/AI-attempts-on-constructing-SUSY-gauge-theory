import ChainHigh
import XuGap.NativeSmoothBandAlias947

/-!
# Controlling the excluded row by the second magnetic difference
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1350000
set_option maxRecDepth 4000

open Module Submodule Finset
variable {ι : Type} [Fintype ι] {L : ℕ} [NeZero L]

variable (p : Orbit ι L)

open Real XuGap.NativeSmoothBandAlias947

theorem angle_range (j : ZMod L) : |angle j| ≤ Real.pi := by
  obtain ⟨a,b⟩ := ZMod.valMinAbs_mem_Ioc j
  have ha : -(L:ℝ) < (j.valMinAbs:ℝ)*2 := by exact_mod_cast a
  have hb : (j.valMinAbs:ℝ)*2 ≤ (L:ℝ) := by exact_mod_cast b
  have hl : 0 < (L:ℝ) := by exact_mod_cast NeZero.pos L
  unfold angle
  apply abs_le.mpr
  constructor
  · apply (le_div_iff₀ hl).mpr
    linarith only [mul_le_mul_of_nonneg_left ha.le Real.pi_pos.le]
  · apply (div_le_iff₀ hl).mpr
    linarith only [mul_le_mul_of_nonneg_left hb Real.pi_pos.le]

def diagonal (j : ZMod L) : ℝ := 2-2*cos (angle j)

omit [NeZero L] in
theorem diagonal_pos (j : ZMod L) : 0 ≤ diagonal j := by
  unfold diagonal
  linarith [Real.cos_le_one (angle j)]

theorem clip_control (j : ZMod L) :
    |clipped (angle j) - sin (angle j)| ≤ 32 * diagonal j := by
  let x := angle j
  have h := half_sin_lower x (angle_range j)
  have a := (div_le_iff₀ pi_pos).mp h
  have b : |x| ≤ |sin (x/2)| * 4 := a.trans
    (mul_le_mul_of_nonneg_left Real.pi_lt_four.le (abs_nonneg _))
  have c := pow_le_pow_left₀ (abs_nonneg _) b 2
  rw [sq_abs,mul_pow,sq_abs] at c
  have e := Real.cos_two_mul (x/2)
  rw [show 2*(x/2)=x by ring] at e
  change |clipped x - sin x| ≤ 32*(2-2*cos x)
  linarith only [clip_sine x,c,e,Real.sin_sq_add_cos_sq (x/2)]

theorem diagonal_last (h : Even L) : diagonal (lastIndex L) = 4 := by
  have t : (L/2 : ℕ)*2 = L := Nat.div_mul_cancel h.two_dvd
  have g : ((L/2:ℕ):ℝ)*2 = L := by exact_mod_cast t
  have e : angle (lastIndex L) = Real.pi := by
    rw [angle,last_value,Int.cast_natCast,div_eq_iff (by exact_mod_cast NeZero.ne L : (L:ℝ) ≠ 0)]
    linarith only [congrArg (fun a : ℝ => Real.pi*a) g]
  rw [diagonal,e,Real.cos_pi]
  norm_num

def secondY (v : Line ι) : Line ι :=
  asSite.symm fun i => (diagonal (p.level i):ℂ) * v i

def secondX (v : Line ι) : Line ι :=
  asSite.symm fun i => v (p.forward i) - 2*v i + v (p.forward.symm i)

omit [NeZero L] in
theorem secondY_entry (v : Line ι) (i : ι) :
    ‖secondY p v i‖ = diagonal (p.level i) * ‖v i‖ := by
  change ‖(diagonal (p.level i):ℂ)*v i‖ = _
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (diagonal_pos _)]

theorem loss_le_second (he : Even L) (v : Line ι) :
    boundaryLoss p v ≤ ‖secondY p v‖^2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  apply sum_le_sum
  intro i _
  split_ifs with e
  · rw [secondY_entry,e,diagonal_last he]
    nlinarith [sq_nonneg ‖v i‖]
  · exact sq_nonneg _

theorem wrong_side (h : speed L ≤ 1/16) (he : Even L) (v : Line ι) :
    Real.sqrt (speed L) * ‖v‖ ≤ ‖shiftBack p.forward (rates p) v‖ + ‖secondY p v‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt (speed_positive L).le]
  have t := mul_nonneg (norm_nonneg (shiftBack p.forward (rates p) v)) (norm_nonneg (secondY p v))
  nlinarith only [t,back_estimate p h v,loss_le_second p he v]

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.angle_range
#print axioms XuGap.MagneticGrid.diagonal_pos
#print axioms XuGap.MagneticGrid.clip_control
#print axioms XuGap.MagneticGrid.diagonal_last
#print axioms XuGap.MagneticGrid.secondY_entry
#print axioms XuGap.MagneticGrid.loss_le_second
#print axioms XuGap.MagneticGrid.wrong_side
