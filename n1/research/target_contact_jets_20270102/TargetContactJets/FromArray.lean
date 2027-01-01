import TargetContactJets.Distribution
import TargetContactJets.Array

/-! Choose the cuts first, before taking the measured subword arrays. In each sector the same readings supply the reduced transform and its derivatives at zero. -/

namespace TargetContactJets
noncomputable section
open MeasureTheory Filter Topology
open scoped ContDiff
open TargetGradedClusters TargetPlaneJets
variable {ι : Type*} {d : ι → ℕ} {m : ℕ}
open scoped ComplexConjugate
variable {R : Type*}
variable {G : Type*} [Group G] [Fintype G]
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
theorem from_array (V : Type*) (F : Ω → (i : ι) → Frame (d i)) :
    ∃ c : (x : Ω) → (i : ι) → Choice (F x i),
      ∀ M : ReadingsOn V F, Admissible μ c M →
      (∀ i, d i = 0 →
        Integrable (fun x => (M x i).joint 0 (M x i).χ) μ ∧
          (∫ x, (M x i).joint 0 (M x i).χ ∂μ) = 0) →
      ∀ (system : R → Row d) (ρ : G →* Module.End ℝ (Data d))
        (σ : G → Module.End ℝ (Output system)),
        Symmetric system ρ σ → Smeared μ system (transforms M) →
        ∃ u, Solution system ρ u := by
  choose c g using fun x i => before_measurement V (F x i)
  refine ⟨c,?_⟩
  intro M a h system ρ σ b e
  refine from_distributions system b (center_from_singletons h) ?_ e
  intro i
  filter_upwards [a i] with x s
  exact reduced_smooth (M x i).χ (M x i).compact (M x i).fits (g x i (M x i) s)

end
end TargetContactJets

#print axioms TargetContactJets.from_array
