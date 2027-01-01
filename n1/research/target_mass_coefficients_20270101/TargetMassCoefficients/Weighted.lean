import TargetMassCoefficients.Energy

/-! Unbounded spectators in the same massless vacuum. Only their vacuum square is used. -/

namespace TargetMassCoefficients
open Polynomial MeasureTheory Filter Paper
open scoped Real ComplexOrder Matrix.Norms.L2Operator Topology
noncomputable section
open Matrix TargetCenteredSusceptibility
open DoubledMassTarget DoubledMassNativePhase DoubledMassNativeJets
variable {N : ℕ+}
open DoubledMassNativeIntegrability
variable {c : SU2 → ℝ}

theorem weighted_pair (β : ℝ) (hc : IsCutoff c) (s : OnSupport N c)
    {μ : Measure (GaugeField (N * 2))} (hm : μ ≤ gaugeMeasure (N * 2))
    (w : GaugeField (N * 2) → ℝ)
    (hw : Integrable (fun U => w U ^ 2 * ‖price β c 0 U‖) μ) :
    Integrable (fun U => |w U| * sizePair β c U) μ ∧
    (∫ U, |w U| * sizePair β c U ∂μ) ≤
      √((∫ U, w U ^ 2 * ‖price β c 0 U‖ ∂μ) *
        (12 * Fintype.card (Paper.Lattice N) * budget β c 0 μ + 4 * budget β c 2 μ)) := by
  let d := 12 * (Fintype.card (Paper.Lattice N) : ℝ)
  have hd : 0 ≤ d := by unfold d; positivity
  have h := (budget_integrable β hc hm 0).const_mul d
  have k := (budget_integrable β hc hm 2).const_mul 4
  have g : Integrable (fun U => d * ‖price β c 0 U‖ + 4 * ‖price β c 2 U‖) μ := h.add k
  have v := aggregate hw g (show Integrable (fun _ => (0 : ℝ)) μ from integrable_zero _ _ _)
    (fun _ => by positivity) (fun _ => by positivity) (fun _ => le_rfl)
  dsimp only at v
  have e : (fun U => |w U| * sizePair β c U) = fun U =>
      √(w U ^ 2 * ‖price β c 0 U‖ * (d * ‖price β c 0 U‖ + 4 * ‖price β c 2 U‖)) := by
    funext U
    have a : 0 ≤ |w U| * sizePair β c U := mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)
    refine (Real.sqrt_sq a).symm.trans ?_
    rw [mul_pow, sq_abs, on_support β hc s U, ← mul_assoc (w U ^ 2)]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
    add_zero, integral_zero, integral_add h k, integral_const_mul] at v
  rw [e]
  exact v

end
end TargetMassCoefficients

#print axioms TargetMassCoefficients.weighted_pair
