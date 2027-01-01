import TargetWardResponse.ShiftSpin

/-! Pointwise control before gauge integration preserves the variable shift and the original normalization. -/

namespace TargetWardResponse
open YM.CF Paper Filter
open scoped Matrix.Norms.L2Operator Topology
noncomputable section
open YM.Lattice YM.CF.Lat
attribute [local instance] opCStarAlgebra
variable {N : ℕ+}
open TargetCenteredSusceptibility hiding price
open TargetMassCoefficients MeasureTheory
open DoubledMassTarget DoubledMassNativePhase DoubledMassNativeJets
open DoubledMassNativeIntegrability
open scoped Real
variable {c : SU2 → ℝ}
open Matrix
open TargetOverlapRow
open TargetForceContacts
variable (x : Paper.Lattice N) (α : Fin 4)
variable (y : Paper.Lattice N) (ρ σ t : Fin 4)

theorem continuous_shift (β : ℝ) (s : Fin 4) (a : Fin 3) :
    Continuous (gluinoShift β x α s a) := by
  unfold gluinoShift
  exact continuous_const.mul (continuous_finsetSum _ fun θ _ => continuous_finsetSum _
    fun η _ => (strength_continuous x θ η a).mul continuous_const)

theorem shift_law (β : ℝ) (c : SU2 → ℝ) (U : GaugeField (N*2)) :
    law β c (shiftCentered x α y ρ σ t β) U =
      ∑ s, ∑ a, ∑ u, (gluinoShift β x α s a U * chargeConj s u) *
        law β c (fermionSite (x,u,a) y ρ σ t) U := by
  unfold shiftCentered
  rw [law_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [law_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [law_sum]
  exact Finset.sum_congr rfl fun u _ => law_smul _ _ (fermionSite (x,u,a) y ρ σ t)
    (fun V => gluinoShift β x α s a V * chargeConj s u) U

theorem shift_measurable (β : ℝ) (hc : IsCutoff c) :
    AEStronglyMeasurable (law β c (shiftCentered x α y ρ σ t β)) (gaugeMeasure (N*2)) := by
  rw [funext (shift_law x α y ρ σ t β c)]
  refine Finset.aestronglyMeasurable_fun_sum _ fun s _ =>
    Finset.aestronglyMeasurable_fun_sum _ fun a _ =>
    Finset.aestronglyMeasurable_fun_sum _ fun u _ => ?_
  exact ((continuous_shift x α β s a).mul (continuous_const (y := chargeConj s u))).aestronglyMeasurable.mul
    (eq_measurable (x,u,a) (letter y ρ σ t) β hc
      (fun l => (continuous_letter y ρ σ t l).continuousOn))

theorem one_row (β : ℝ) (hc : IsCutoff c) (m : ℕ)
    (d : 1 + m * 2 < separation y x) (u : Fin 4) (a : Fin 3) (U : GaugeField (N*2)) :
    ‖law β c (fermionSite (x,u,a) y ρ σ t) U‖ ≤
      (256 * rho^m * √3) * ‖price β c 0 U‖ := by
  refine paid (x,u,a) (letter y ρ σ t) β hc m ?_ (Real.sqrt_nonneg 3) ?_ U
  · intro V _ l h
    unfold letter at h
    split at h
    · rename_i e
      rw [e.1, separation_comm]
      exact d
    exact (h rfl).elim
  intro V _
  rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  exact letter_cost y ρ σ t V

end
end TargetWardResponse

#print axioms TargetWardResponse.continuous_shift
#print axioms TargetWardResponse.shift_law
#print axioms TargetWardResponse.shift_measurable
#print axioms TargetWardResponse.one_row
