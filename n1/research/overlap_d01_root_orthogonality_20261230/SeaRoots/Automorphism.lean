import SeaRoots.Site

/-! The change of frame acts by an algebra automorphism on the original slot matrix. Its inverse is continuous, so it commutes with the totalized series even outside the admitted set. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaRoots

set_option maxHeartbeats 1400000
set_option maxRecDepth 4300

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
  ActualU1BlockShiftU01 SeaRows
variable {n : ℕ} [NeZero n]

variable {k : ℕ}

def turn (g : Frames k) : Op k ≃ₐ[ℂ] Op k where
  toFun X := frame g * X * star (frame g)
  invFun X := star (frame g) * X * frame g
  left_inv X := by dsimp only; rw [← mul_assoc,← mul_assoc,cancel_left,one_mul,mul_assoc,cancel_left,mul_one]
  right_inv X := by dsimp only; rw [← mul_assoc,← mul_assoc,cancel_right,one_mul,mul_assoc,cancel_right,mul_one]
  map_mul' X Y := by
    simp only [mul_assoc]
    rw [← mul_assoc (star (frame g)) (frame g),cancel_left,one_mul]
  map_add' X Y := by rw [mul_add,add_mul]
  commutes' z := by
    rw [Algebra.algebraMap_eq_smul_one,mul_smul_comm,mul_one,smul_mul_assoc,cancel_right]

theorem turn_star (g : Frames k) (X : Op k) : turn g (star X) = star (turn g X) := by
  change frame g * star X * star (frame g) = star (frame g * X * star (frame g))
  rw [star_mul,star_star,star_mul,mul_assoc]

theorem turn_spin (g : Frames k) (A : SpinM) : turn g (liftSpin A) = liftSpin A := by
  change frame g * liftSpin A * star (frame g) = _
  rw [with_spin,mul_assoc,cancel_right,mul_one]

theorem turn_sum (g : Frames k) (f : ℕ → Op k) :
    turn g (∑' j, f j) = ∑' j, turn g (f j) := by
  let T := (turn g).toLinearEquiv.toContinuousLinearEquiv
  exact T.map_tsum

theorem turn_one (g : Frames k) : turn g 1 = 1 := by
  change frame g * 1 * star (frame g) = 1
  rw [mul_one,cancel_right]

theorem turn_polarity (g : Frames k) (X : Op k) :
    turn g (polarity X) = polarity (turn g X) := by
  have hp (Y : Op k) (j : ℕ) : turn g (Y ^ j) = turn g Y ^ j := by
    induction j with
    | zero => rw [pow_zero,pow_zero,turn_one]
    | succ i h => rw [pow_succ,map_mul,h,pow_succ]
  simp only [polarity,slack,map_mul,map_smul,turn_sum,hp,map_sub,turn_one]

#print axioms XuGap.SeaRoots.turn
#print axioms XuGap.SeaRoots.turn_star
#print axioms XuGap.SeaRoots.turn_spin
#print axioms XuGap.SeaRoots.turn_sum
#print axioms XuGap.SeaRoots.turn_one
#print axioms XuGap.SeaRoots.turn_polarity

end XuGap.SeaRoots
