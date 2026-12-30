import PairCoordinates

/-! Undo the winding in the first coordinate at a quadratic cost in the frequency. -/
noncomputable section
namespace XuGap.MagneticGrid.Recovered
open scoped BigOperators Matrix
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Real
theorem multiple_sine (K : ℕ) (x : ℝ) : |sin (K*x)| ≤ K*|sin x| := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Nat.cast_succ,add_mul,one_mul,sin_add,add_mul,one_mul]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul]
    exact add_le_add ((mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one x)).trans ih)
      (mul_le_of_le_one_left (abs_nonneg _) (abs_cos_le_one _))

def circleSq (x y : ℝ) := (cos x-cos y)^2 + (sin x-sin y)^2

theorem circle_sq (x y : ℝ) : circleSq x y = 4*sin ((x-y)/2)^2 := by
  have e := cos_two_mul' ((x-y)/2)
  rw [show 2*((x-y)/2) = x-y by ring,cos_sub] at e
  unfold circleSq
  linarith only [e,sin_sq_add_cos_sq x,sin_sq_add_cos_sq y,sin_sq_add_cos_sq ((x-y)/2)]

theorem harmonic_bound (K : ℕ) (x y : ℝ) :
    (cos (K*x)-cos (K*y))^2 ≤ (K:ℝ)^2 * circleSq x y := by
  have b := pow_le_pow_left₀ (abs_nonneg _) (multiple_sine K ((x-y)/2)) 2
  rw [mul_pow,sq_abs,sq_abs] at b
  have a : (cos (K*x)-cos (K*y))^2 ≤ circleSq (K*x) (K*y) :=
    le_add_of_nonneg_right (sq_nonneg _)
  rw [circle_sq,show (K*x-K*y)/2 = K*((x-y)/2) by ring] at a
  rw [circle_sq]
  linarith only [a,b]

#print axioms XuGap.MagneticGrid.Recovered.multiple_sine
#print axioms XuGap.MagneticGrid.Recovered.circleSq
#print axioms XuGap.MagneticGrid.Recovered.circle_sq
#print axioms XuGap.MagneticGrid.Recovered.harmonic_bound

end XuGap.MagneticGrid.Recovered
end
