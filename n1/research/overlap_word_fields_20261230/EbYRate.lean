import EbYClaim

/-! The time mesh and summable remainder used in the telescoping argument. -/
noncomputable section
open Filter Topology Set
open scoped NNReal
namespace SlabTransfer

theorem scale_pos (n : ℕ) : 0 < scale n := by unfold scale; positivity

theorem scale_double (n : ℕ) : 2 * scale (n+1) = scale n := by
  unfold scale
  rw [pow_succ]
  ring

theorem step_pos (n : ℕ) : 0 < step n := by unfold step; positivity

theorem step_real (n : ℕ) : (step n : ℝ) = 3/4 * scale n := by
  simp [step,scale]

theorem step_le (n : ℕ) : (step n : ℝ) ≤ scale n := by
  rw [step_real]
  linarith [scale_pos n]

theorem step_double (n : ℕ) : step (n+1) + step (n+1) = step n := by
  apply NNReal.eq
  rw [NNReal.coe_add,step_real,step_real]
  linarith [scale_double n]

theorem mesh : Tendsto scale atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

theorem step_zero : Tendsto (fun n => (step n : ℝ)) atTop (𝓝 0) := by
  simp only [step_real]
  simpa using mesh.const_mul (3/4 : ℝ)

#print axioms SlabTransfer.scale_pos
#print axioms SlabTransfer.scale_double
#print axioms SlabTransfer.step_pos
#print axioms SlabTransfer.step_real
#print axioms SlabTransfer.step_le
#print axioms SlabTransfer.step_double
#print axioms SlabTransfer.mesh
#print axioms SlabTransfer.step_zero
end SlabTransfer
