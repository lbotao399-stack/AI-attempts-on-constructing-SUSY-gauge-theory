import XuGap.FinitePart

/-! Take a common finite part on a finite algebraic quotient. Individual coefficients may diverge. -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 1800000
set_option maxRecDepth 5400

variable {E : Type*} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]

theorem common_finite_part (c : FinitePart) (D : ℝ → E) :
    ∃ x : E, ∀ l : E →ₗ[ℂ] ℂ, c.value (fun t => l (D t)) = l x := by
  classical
  let B := Module.finBasis ℂ E
  let a (i : Fin (Module.finrank ℂ E)) (t : ℝ) := B.repr (D t) i
  refine ⟨∑ i, c.value (a i) • B i, fun l => ?_⟩
  have h : (fun t => l (D t)) = ∑ i, (l (B i)) • a i := by
    funext t
    have eq := congrArg l (B.sum_repr (D t))
    rw [map_sum] at eq
    simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,map_smul,a,mul_comm] using eq.symm
  rw [h,map_sum,map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul,map_smul,smul_eq_mul,smul_eq_mul,mul_comm]

theorem equal_part_of_difference (c : FinitePart) {f g : ℝ → ℂ}
    (h : Tendsto (fun t => f t - g t) atTop (𝓝 0)) :
    c.value f = c.value g := by
  have k : c.value (f - g) = 0 := c.limit h
  rwa [map_sub,sub_eq_zero] at k

#print axioms XuGap.NativeSchwartz.common_finite_part
#print axioms XuGap.NativeSchwartz.equal_part_of_difference
end XuGap.NativeSchwartz
