import ChargeLimit.APPeriodic

/-! Continuous shift parameters, including both wrapped signs on the actual mesh. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Screening

open Matrix
open Propagator (fourier frequency momentum)
variable {N : ℕ+} {cut k l p q : Lattice N} {i j : Fin 4}
open Dispersion (Spin Phase Momentum)
open scoped Kronecker
open Dispersion (phase)

def offset (i : Fin 4) (t : ℝ) : Momentum := fun j => if j = i then t else 0

lemma offset_neg (i : Fin 4) (t : ℝ) : offset i (-t) = -offset i t := by
  funext j
  by_cases hj : j = i <;> simp [offset,hj]

lemma offset_smul (i : Fin 4) (s t : ℝ) : offset i (s*t) = s • offset i t := by
  funext j
  simp [offset,mul_ite]

lemma offset_zero (i : Fin 4) : offset i 0 = 0 := by
  funext j
  simp [offset]

lemma offset_norm (i : Fin 4) (t : ℝ) : ‖offset i t‖ = |t| := by
  apply le_antisymm
  · rw [pi_norm_le_iff_of_nonneg (abs_nonneg _)]
    intro j
    simp only [offset]
    split_ifs <;> simp
  simpa [offset] using norm_le_pi_norm (offset i t) i

lemma plus (p : Lattice N) (i : Fin 4) :
    phase (momentum p + offset i (mesh N)) = frequency (p + unitStep i) := by
  funext j
  rw [raise]
  change phaseOf (momentum p j + offset i (mesh N) j) = phaseOf (momentum p j) * _
  rw [phase_add,offset]
  split_ifs <;> simp [rootOf,phaseOf]

lemma minus (p : Lattice N) (i : Fin 4) :
    phase (momentum p + offset i (-mesh N)) = frequency (p - unitStep i) := by
  funext j
  have hu := raise (p - unitStep i) i j
  rw [sub_add_cancel] at hu
  change phaseOf (momentum p j + offset i (-mesh N) j) = _
  rw [phase_add,show phaseOf (momentum p j) = frequency p j from rfl,hu,offset,mul_assoc]
  split_ifs <;> simp [rootOf,phaseOf,← Complex.exp_add]

end ChargeLimit.Screening
