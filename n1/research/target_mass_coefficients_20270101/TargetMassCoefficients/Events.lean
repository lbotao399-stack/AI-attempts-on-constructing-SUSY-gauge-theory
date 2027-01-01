import TargetMassCoefficients.Integral

/-! A joint bound on any part of the fine gauge measure. The vacuum in each integrand remains the original full one. -/

namespace TargetMassCoefficients
open Polynomial MeasureTheory Filter Paper
open scoped Real ComplexOrder Matrix.Norms.L2Operator Topology
noncomputable section
open Matrix TargetCenteredSusceptibility
open DoubledMassTarget DoubledMassNativePhase DoubledMassNativeJets
variable {N : ℕ+}
open DoubledMassNativeIntegrability
variable {c : SU2 → ℝ}

def sizePair (β : ℝ) (c : SU2 → ℝ) (U : GaugeField (N * 2)) : ℝ :=
  √(∑ i, ∑ j, ‖raw β c U i j‖ ^ 2)

def budget (β : ℝ) (c : SU2 → ℝ) (j : ℕ) (μ : Measure (GaugeField (N * 2))) : ℝ :=
  ∫ U, ‖price β c j U‖ ∂μ

theorem budget_integrable (β : ℝ) (hc : IsCutoff c) {μ : Measure (GaugeField (N * 2))}
    (hm : μ ≤ gaugeMeasure (N * 2)) (j : ℕ) :
    Integrable (fun U => ‖price β c j U‖) μ :=
  (((TargetCenteredSusceptibility.integrable N β hc true j).div_const
    (vacuumZ N β c)).norm).mono_measure hm

theorem dimension (N : ℕ+) :
    (Fintype.card (Component N) : ℝ) = 12 * (Fintype.card (Paper.Lattice N) : ℝ) := by
  rw [DoubledMassNativeReparam.comp_card, DoubledMassNativeReparam.pfDegree_eq]
  push_cast
  ring

theorem event (β : ℝ) (hc : IsCutoff c) {μ : Measure (GaugeField (N * 2))}
    (hm : μ ≤ gaugeMeasure (N * 2)) :
    Integrable (sizePair (N := N) β c) μ ∧
    (∫ U, sizePair (N := N) β c U ∂μ) ≤
      √(budget β c 0 μ * (12 * Fintype.card (Paper.Lattice N) * budget β c 0 μ +
        4 * budget β c 2 μ)) + √2 * budget β c 1 μ := by
  let d := (Fintype.card (Component N) : ℝ)
  have hd : 0 ≤ d := Nat.cast_nonneg _
  have ia := budget_integrable β hc hm 0
  have ib := budget_integrable β hc hm 2
  have ic := budget_integrable β hc hm 1
  have b' : Integrable (fun U => d * ‖price β c 0 U‖ + 4 * ‖price β c 2 U‖) μ :=
    (ia.const_mul d).add (ib.const_mul 4)
  have e := aggregate ia b' ic (fun _ => norm_nonneg _) (fun _ => by positivity)
    (fun _ => norm_nonneg _)
  have g : (sizePair (N := N) β c) = fun U =>
      √(‖price β c 0 U‖ * (d * ‖price β c 0 U‖ + 4 * ‖price β c 2 U‖) +
        2 * ‖price β c 1 U‖ ^ 2) := by
    funext U
    rw [sizePair, point_square β hc]
    congr 1
    unfold d
    ring
  rw [g, ← dimension N]
  dsimp only at e
  rw [integral_add (ia.const_mul d) (ib.const_mul 4), integral_const_mul, integral_const_mul] at e
  exact e

end
end TargetMassCoefficients

#print axioms TargetMassCoefficients.sizePair
#print axioms TargetMassCoefficients.budget
#print axioms TargetMassCoefficients.budget_integrable
#print axioms TargetMassCoefficients.dimension
#print axioms TargetMassCoefficients.event
