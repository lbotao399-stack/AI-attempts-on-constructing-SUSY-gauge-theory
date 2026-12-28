import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.Dimension.Finite
import D4Bridge.SpinPolynomials

/-! Distinct dilation weights force a finite chain of powers in the algebra of endomorphisms. -/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace FourierTransform
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

variable {E : Type} [Ring E] [Algebra ℝ E] [FiniteDimensional ℝ E]

theorem dilation_nilpotent (s t x : E) (a : s*t = 1) (b : t*s = 1)
    (k : s*x*t = (2:ℝ) • x) : ∃ n : ℕ, x^n = 0 := by
  let L : Module.End ℝ E :=
    { toFun := fun y => s*y*t
      map_add' := by intros; rw [mul_add,add_mul]
      map_smul' := by intros; simp [mul_smul_comm,smul_mul_assoc] }
  have r (i : ℕ) : s*x^i*t = (2:ℝ)^i • x^i := by
    induction i with
    | zero => simp [a]
    | succ i ih =>
      have m : s*x^(i+1)*t = (s*x^i*t)*(s*x*t) := by
        simp only [pow_succ,← mul_assoc]
        rw [mul_assoc (s*x^i) t s,b,mul_one]
      rw [m,ih,k,smul_mul_assoc,mul_smul_comm,smul_smul,pow_succ,pow_succ]
  by_contra! h
  refine Module.Finite.not_linearIndependent_of_infinite (R := ℝ) (fun i : ℕ => x^i) ?_
  apply Module.End.eigenvectors_linearIndependent' L (fun i : ℕ => (2:ℝ)^i)
  · exact (pow_right_strictMono₀ (show (1:ℝ) < 2 by norm_num)).injective
  exact fun i => ⟨Module.End.mem_eigenspace_iff.mpr (r i),h i⟩

#print axioms XuGap.NativeSchwartz.dilation_nilpotent
end XuGap.NativeSchwartz
