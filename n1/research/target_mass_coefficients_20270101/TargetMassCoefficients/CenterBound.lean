import TargetMassCoefficients.CenterSquare

/-! The exact cost of a centered two-slot matrix on the index-compatible support. -/

namespace TargetMassCoefficients
open Polynomial MeasureTheory Filter Paper
open scoped Real ComplexOrder Matrix.Norms.L2Operator Topology
noncomputable section
open Matrix TargetCenteredSusceptibility
open DoubledMassTarget DoubledMassNativePhase DoubledMassNativeJets
variable {N : ℕ+}
open DoubledMassNativeIntegrability
variable {c : SU2 → ℝ}

def centerSize (β : ℝ) (c : SU2 → ℝ) (U : GaugeField (N * 2)) : ℝ :=
  √(∑ i, ∑ j, ‖centered β c U i j‖ ^ 2)

theorem centerSize_eq (β : ℝ) (hc : IsCutoff c) (s : OnSupport N c)
    (U : GaugeField (N * 2)) :
    centerSize β c U ^ 2 = 4 * ‖price β c 0 U‖ * ‖price β c 2 U‖ := by
  rw [centerSize, Real.sq_sqrt (by positivity), centered_square β hc, odd_point β s U, norm_zero]
  ring

theorem center_weight (β : ℝ) (hc : IsCutoff c) (s : OnSupport N c)
    {μ : Measure (GaugeField (N * 2))} (hm : μ ≤ gaugeMeasure (N * 2))
    (w : GaugeField (N * 2) → ℝ)
    (hw : Integrable (fun U => w U ^ 2 * ‖price β c 0 U‖) μ) :
    Integrable (fun U => |w U| * centerSize β c U) μ ∧
    (∫ U, |w U| * centerSize β c U ∂μ) ≤
      2 * √((∫ U, w U ^ 2 * ‖price β c 0 U‖ ∂μ) * budget β c 2 μ) := by
  have k := (budget_integrable β hc hm 2).const_mul 4
  have v := aggregate hw k (show Integrable (fun _ => (0 : ℝ)) μ from integrable_zero _ _ _)
    (fun _ => by positivity) (fun _ => by positivity) (fun _ => le_rfl)
  dsimp only at v
  have e : (fun U => |w U| * centerSize β c U) = fun U =>
      √(w U ^ 2 * ‖price β c 0 U‖ * (4 * ‖price β c 2 U‖)) := by
    funext U
    have a : 0 ≤ |w U| * centerSize β c U :=
      mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)
    refine (Real.sqrt_sq a).symm.trans ?_
    rw [mul_pow, sq_abs, centerSize_eq β hc s U]
    congr 1
    ring
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
    add_zero, integral_zero, integral_const_mul] at v
  rw [e]
  refine ⟨v.1, v.2.trans_eq ?_⟩
  unfold budget
  rw [mul_left_comm _ 4, Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 4)]
  norm_num

end
end TargetMassCoefficients

#print axioms TargetMassCoefficients.centerSize
#print axioms TargetMassCoefficients.centerSize_eq
#print axioms TargetMassCoefficients.center_weight
