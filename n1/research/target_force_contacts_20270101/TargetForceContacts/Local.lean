import TargetForceContacts.Fermion

/-! A bounded multiplier can use the entire gauge configuration. In particular the local and distant strengths share one density. -/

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

theorem multiplied (β : ℝ) (hc : IsCutoff c) (m : ℕ) (d : 1 + m * 2 < separation y i.1)
    (f : GaugeField (N*2) → ℂ) (hf : Measurable f) (bf : ∀ U, ‖f U‖ ≤ 1) :
    Integrable (law β c (fun U => f U • fermionSite i y ρ σ t U)) (gaugeMeasure (N*2)) ∧
    ‖expectation β c (fun U => f U • fermionSite i y ρ σ t U)‖ ≤ 256 * rho^m * √3 := by
  have h := fermion_result i y ρ σ t β hc m d
  have e : law β c (fun U => f U • fermionSite i y ρ σ t U) =
      fun U => f U * law β c (fermionSite i y ρ σ t) U := funext (law_smul _ _ _ _)
  rw [← reading_law, e]
  refine ⟨h.1.bdd_mul hf.aestronglyMeasurable (ae_of_all _ bf), ?_⟩
  refine (norm_integral_le_of_norm_le h.1.norm (ae_of_all _ fun U => ?_)).trans h.2.1
  rw [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (bf U)

def withStrength (θ η : Fin 4) (U : GaugeField (N*2)) : Grassmann N :=
  fieldStrength U i.1 θ η i.2.2 • fermionSite i y ρ σ t U

theorem two_strengths (θ η : Fin 4) (β : ℝ) (hc : IsCutoff c)
    (m : ℕ) (d : 1 + m * 2 < separation y i.1) :
    Integrable (law β c (withStrength i y ρ σ t θ η)) (gaugeMeasure (N*2)) ∧
    ‖expectation β c (withStrength i y ρ σ t θ η)‖ ≤ 256 * rho^m * √3 :=
  multiplied i y ρ σ t β hc m d _ (strength_continuous i.1 θ η i.2.2).measurable
    (fun U => strength_bound U _ _ _ _)

end
end TargetForceContacts

#print axioms TargetForceContacts.multiplied
#print axioms TargetForceContacts.withStrength
#print axioms TargetForceContacts.two_strengths
