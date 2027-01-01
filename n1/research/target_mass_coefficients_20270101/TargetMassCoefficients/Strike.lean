import TargetMassCoefficients.Fixed

/-! A literal derivative at a stored gauge link. The follower coefficients need continuity only on regular fields. -/

namespace TargetMassCoefficients
open Polynomial MeasureTheory Filter Paper
open scoped Real ComplexOrder Matrix.Norms.L2Operator Topology
noncomputable section
open Matrix TargetCenteredSusceptibility
open DoubledMassTarget DoubledMassNativePhase DoubledMassNativeJets
variable {N : ℕ+}
open DoubledMassNativeIntegrability
variable {c : SU2 → ℝ}
variable (e : Paper.Lattice N × Fin 4) (a : Fin 3)

/-- Contract the disappearing letter before paying a row norm. -/
def follow (b : GaugeField (N * 2) → Component N → ℂ)
    (U : GaugeField (N * 2)) (k : Component N) : ℂ :=
  ∑ l, b U l * overlapSlope (opposite N) (fermionLinks U) e a l k

def strike (i : Component N) (b : GaugeField (N * 2) → Component N → ℂ)
    (U : GaugeField (N * 2)) : FieldOp N :=
  Matrix.of fun j k => if i = j then follow e a b U k else 0

theorem strike_continuous (i : Component N) (b : GaugeField (N * 2) → Component N → ℂ)
    (hb : ∀ l, ContinuousOn (fun U => b U l) {U | Regular (fermionLinks U)}) (j k) :
    ContinuousOn (fun U => strike e a i b U j k) {U | Regular (fermionLinks U)} := by
  by_cases h : i = j
  · simp only [strike, Matrix.of_apply, if_pos h, follow]
    refine continuousOn_finsetSum _ fun l _ => (hb l).mul ?_
    have t := (overlapSlope_continuous (opposite N) e a).comp
      (links_continuous (N := N)).continuousOn (fun _ g => g)
    exact fun U g => (continuous_id.matrix_elem l k).continuousAt.comp_continuousWithinAt
      (t U g)
  · simp only [strike, Matrix.of_apply, if_neg h]
    exact continuousOn_const

theorem strike_cost (i : Component N) (b : GaugeField (N * 2) → Component N → ℂ)
    (U : GaugeField (N * 2)) :
    fieldCost (strike e a i b U) = ∑ k, ‖follow e a b U k‖ ^ 2 := by
  unfold fieldCost
  rw [Finset.sum_eq_single i]
  · simp [strike]
  · intro j _ hj
    simp [strike, Ne.symm hj]
  · simp

theorem strike_word (i : Component N) (b : GaugeField (N * 2) → Component N → ℂ)
    (U : GaugeField (N * 2)) :
    mark (strike e a i b U) = ∑ l, ∑ k, (b U l *
      overlapSlope (opposite N) (fermionLinks U) e a l k) • wick i k := by
  unfold mark
  rw [Finset.sum_eq_single i]
  · simp only [strike, Matrix.of_apply, if_true, follow, Finset.sum_smul]
    rw [Finset.sum_comm]
  · intro j _ hj
    simp [strike, Ne.symm hj]
  · simp

end
end TargetMassCoefficients

#print axioms TargetMassCoefficients.follow
#print axioms TargetMassCoefficients.strike
#print axioms TargetMassCoefficients.strike_continuous
#print axioms TargetMassCoefficients.strike_cost
#print axioms TargetMassCoefficients.strike_word
