import ReadingFit.Smooth

/-! Coordinate derivatives are taken before restricting the momentum mesh. This lemma reduces smooth ambient inputs to any one axis. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix
open Real
open scoped ContDiff
namespace ReadingFit

def axis (μ : Fin 4) (t : ℝ) (ν : Fin 4) := if ν = μ then t else 0

theorem axis_zero (μ : Fin 4) : axis μ 0 = 0 := by ext ν; simp [axis]

theorem axis_has (μ ν : Fin 4) :
    HasDerivAt (fun t => axis μ t ν) (if ν = μ then 1 else 0) 0 := by
  by_cases e : ν = μ
  · simp only [axis,if_pos e]
    exact hasDerivAt_id' _
  · simp only [axis,if_neg e]
    exact hasDerivAt_const _ _

theorem at_axis {f : Vector4 → ℝ} (h : ContDiffAt ℝ ∞ f 0) (μ : Fin 4) :
    HasDerivAt (fun t => f (axis μ t)) (deriv (fun t => f (axis μ t)) 0) 0 := by
  have k : DifferentiableAt ℝ f (axis μ 0) := by
    rw [axis_zero]
    exact h.differentiableAt (by simp)
  have e : DifferentiableAt ℝ (axis μ) 0 :=
    differentiableAt_pi.mpr fun ν => (axis_has μ ν).differentiableAt
  exact (k.comp 0 e).hasDerivAt

theorem wave_has (M : ℕ) (μ ν : Fin 4) :
    HasDerivAt (fun t => wave (scale M (axis μ t)) ν)
      ((if ν = μ then 1 else 0) / (M:ℝ)) 0 := by
  have h := ((axis_has μ ν).div_const (M:ℝ)).sin
  rw [axis_zero,Pi.zero_apply,zero_div,Real.cos_zero,one_mul] at h
  exact h

end ReadingFit

#print axioms ReadingFit.axis_zero
#print axioms ReadingFit.axis_has
#print axioms ReadingFit.at_axis
#print axioms ReadingFit.wave_has
