import Mathlib.Analysis.SpecialFunctions.Integrals
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
namespace XuGap.NativeSchwartz
open MeasureTheory intervalIntegral

theorem originalU11AdjointKernelIntegral851 (κ:ℝ):
    (∫ t in -κ..κ,(t^2-κ^2/3)^2)=(8:ℝ)*κ^5/45:=by
  have he : (fun t:ℝ=>(t^2-κ^2/3)^2)=fun t=> t^4+ (-(2*κ^2/3))*t^2+(κ^4/9) := by
    funext t
    ring
  rw [he,intervalIntegral.integral_add,intervalIntegral.integral_add,
    intervalIntegral.integral_const_mul,integral_pow,integral_pow,
    intervalIntegral.integral_const]
  · simp only [smul_eq_mul]
    ring
  all_goals apply Continuous.intervalIntegrable
            fun_prop

/-- Scalar Cauchy/Plancherel receiver for the massless contribution.
The weighted Fourier direction integral has lower bound 45πκ^-5 I²,
and multiplying by 4π sphere area gives the original 180π². -/
theorem originalU11AdjointMasslessFloor851 {κ I C:ℝ}
    (hκ:0<κ) (h:I^2≤(1/4)*(8*κ^5/45)*C):
    45*Real.pi/κ^5*I^2≤2*Real.pi*C := by
  have z:=mul_le_mul_of_nonneg_left h (show 0≤45*Real.pi/κ^5 by positivity)
  calc
    _ ≤ (45*Real.pi/κ^5)*((1/4)*(8*κ^5/45)*C):=z
    _ = _ := by field_simp [hκ.ne'];ring

#print axioms originalU11AdjointKernelIntegral851
#print axioms originalU11AdjointMasslessFloor851
end XuGap.NativeSchwartz
