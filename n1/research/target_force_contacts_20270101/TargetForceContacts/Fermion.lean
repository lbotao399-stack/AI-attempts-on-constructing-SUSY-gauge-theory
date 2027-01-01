import TargetForceContacts.Vacuum

/-! One actual strength letter in the fermion equation. Its three coefficients remain inside the integral. -/

namespace TargetForceContacts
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
variable (z : Paper.Lattice N) (μ : Fin 4) (a : Fin 3) (i : Component N)
variable (y : Paper.Lattice N) (ρ σ t : Fin 4)

def fermionSite (U : GaugeField (N*2)) : Grassmann N :=
  mark (eqMark i (letter y ρ σ t) U)

theorem explicit_field (U : GaugeField (N*2)) :
    fermionSite i y ρ σ t U =
      ∑ j, actualD U i j • ∑ b, fieldStrength U y ρ σ b • wick j (y,t,b) := by
  simp only [fermionSite, mark, eqMark, Matrix.of_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← collapse y ρ σ t U (wick j), Finset.smul_sum]
  exact Finset.sum_congr rfl fun l _ => by rw [smul_smul]

theorem fermion_result (β : ℝ) (hc : IsCutoff c) (m : ℕ)
    (d : 1 + m * 2 < separation y i.1) :
    Integrable (law β c (fermionSite i y ρ σ t)) (gaugeMeasure (N*2)) ∧
    (∫ U, ‖law β c (fermionSite i y ρ σ t) U‖ ∂gaugeMeasure (N*2)) ≤ 256 * rho^m * √3 ∧
    ‖expectation β c (fermionSite i y ρ σ t)‖ ≤ 256 * rho^m * √3 := by
  have g := vacuum_cost i (letter y ρ σ t) β hc m
    (fun l => (continuous_letter y ρ σ t l).continuousOn) (by
      intro U _ l h
      unfold letter at h
      split at h
      · rename_i e
        rw [e.1, separation_comm]
        exact d
      exact (h rfl).elim) (Real.sqrt_nonneg 3) (fun U _ => by
        rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
        exact letter_cost y ρ σ t U)
  refine ⟨g.1,g.2,?_⟩
  rw [← reading_law]
  exact (norm_integral_le_integral_norm _).trans g.2

end
end TargetForceContacts

#print axioms TargetForceContacts.fermionSite
#print axioms TargetForceContacts.explicit_field
#print axioms TargetForceContacts.fermion_result
