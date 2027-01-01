import TargetOverlapRow.Doubled

/-! The one-deletion term of the actual, ordered strength word, summed before taking its absolute value. -/

namespace TargetOverlapRow
open YM.CF Paper Filter
open scoped Matrix.Norms.L2Operator Topology
noncomputable section
open YM.Lattice YM.CF.Lat
attribute [local instance] opCStarAlgebra
variable {N : ℕ+}
open TargetCenteredSusceptibility TargetMassCoefficients MeasureTheory
open DoubledMassTarget DoubledMassNativePhase DoubledMassNativeJets
open DoubledMassNativeIntegrability
open scoped Real
variable {c : SU2 → ℝ}
variable (e : Paper.Lattice N × Fin 4) (a : Fin 3)

def removedField (i : Component N) (W : GaugeField (N*2) → Grassmann N)
    (U : GaugeField (N*2)) : Grassmann N :=
  ∑ l, ∑ k, overlapSlope (opposite N) (fermionLinks U) e a l k •
    (wick i k * Paper.deriv l (W U))

theorem ordered (i : Component N) (y : Paper.Lattice N) (ρ σ t : Fin 4) :
    removedField e a i (fun U => latticeField y U (.strength ρ σ t)) =
      oneRemoved e a i (letter y ρ σ t) := by
  funext U
  unfold removedField oneRemoved
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => ?_
  rw [differentiating, mul_smul_comm, mul_one, smul_smul, mul_comm]

theorem actual_support (y : Paper.Lattice N) (ρ σ t : Fin 4) (m : ℕ)
    (d : far m y e) (U : GaugeField (N*2)) (l : Component N)
    (h : letter y ρ σ t U l ≠ 0) : far m l.1 e := by
  unfold letter at h
  split at h
  · rename_i hl
    rw [hl.1]
    exact d
  exact (h rfl).elim

theorem actual_estimate (i : Component N) (y : Paper.Lattice N) (ρ σ t : Fin 4)
    (β : ℝ) (hc : IsCutoff c) (s : OnSupport N c) (m : ℕ) (d : far m y e) :
    ‖expectation β c (removedField e a i (fun U => latticeField y U (.strength ρ σ t)))‖ ≤
      2 * (amplitude * rate^m * √3) * √‖actualCenterSecond N β c‖ := by
  rw [ordered]
  exact (distant e a β hc s i m (letter y ρ σ t)
    (fun l => (continuous_letter y ρ σ t l).continuousOn)
    (fun U _ => actual_support e y ρ σ t m d U)
    (Real.sqrt_nonneg 3) (fun U _ => by
      rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
      exact letter_cost y ρ σ t U)).2.2

end
end TargetOverlapRow

#print axioms TargetOverlapRow.removedField
#print axioms TargetOverlapRow.ordered
#print axioms TargetOverlapRow.actual_support
#print axioms TargetOverlapRow.actual_estimate
