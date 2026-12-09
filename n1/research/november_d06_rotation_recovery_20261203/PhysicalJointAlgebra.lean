import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! Algebra and finite Fourier-test comparison for the D06 local mass joint law.
The gauge estimates and the continuum convergence theorem remain analytic.
The tests below use real components; imaginary components are treated separately. -/
namespace D06PhysicalJoint

theorem testError {ι : Type*} (I : Finset ι) (w C D E : ι → ℚ)
    (h : ∀ i ∈ I, |C i - D i| ≤ E i) :
    |∑ i ∈ I, w i * C i - ∑ i ∈ I, w i * D i| ≤ ∑ i ∈ I, |w i| * E i := by
  rw [← Finset.sum_sub_distrib]
  calc
    |∑ i ∈ I, (w i * C i - w i * D i)| ≤ ∑ i ∈ I, |w i * C i - w i * D i| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ _ := Finset.sum_le_sum (fun i hi => by
      rw [← mul_sub, abs_mul]
      exact mul_le_mul_of_nonneg_left (h i hi) (abs_nonneg _))

theorem phaseJacobian (r l k : ℚ) :
   2*r*l + r^2+l^2-k^2 = (r+l)^2-k^2 := by ring

theorem thresholdPrimitive (s k : ℚ) :
    (s^3/3-k^2*s)-(k^3/3-k^2*k) = (s-k)^2*(s+2*k)/3 := by ring

/-- Multiplying out the pi-powers and radial Jacobian leaves these rationals. -/
theorem localDensity (s : ℚ) :
    (3/32:ℚ)*(s^2*(s^3/3)-s^5/5) = s^5/80 := by ring

theorem totalMass (s : ℚ) : (1/80:ℚ)*(s^6/6)=s^6/480 := by ring

theorem coneSpeed (s v : ℚ) :
    (3/32:ℚ)*(s^2-(s*v)^2)*(s*v)^2*s =
      (s^5/80)*((15/2:ℚ)*v^2*(1-v^2)) := by ring

theorem speedMoments : (15/2:ℚ)*(1/3-1/5)=1 ∧ (15/2:ℚ)*(1/5-1/7)=3/7 :=
    by constructor <;> norm_num

#print axioms testError
#print axioms phaseJacobian
#print axioms thresholdPrimitive
#print axioms localDensity
#print axioms totalMass
#print axioms coneSpeed
#print axioms speedMoments
end D06PhysicalJoint
