import TargetContactJets.FromArray
import TargetContactJets.Difference
import TargetContactJets.Probe

/-! Simultaneous realization by diagonal distributions. Every occurrence is tested at its actual incident momentum and degree with the same finite cutoff function. -/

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
def testedRow (r : Row d) (u : Data d) (p : Chart (4*r.inputs)) :=
  ∑ j, let a := r.terms j
       orient a.flipped (a.factor p * diagonal u a.child (r.budget-a.degree)
          (probe (merge a.dest p)))

theorem tested_eq (r : Row d) (u : Data d) (p : Chart (4*r.inputs)) :
    testedRow r u p = value r u p := by
  simp only [testedRow,read_probe,value,numberTerm]

theorem simultaneous_contacts (V : Type*) (F : Ω → (i : ι) → Frame (d i)) :
    ∃ c : (x : Ω) → (i : ι) → Choice (F x i),
      ∀ M : ReadingsOn V F, Admissible μ c M →
      (∀ i, d i = 0 →
        Integrable (fun x => (M x i).joint 0 (M x i).χ) μ ∧
          (∫ x, (M x i).joint 0 (M x i).χ ∂μ) = 0) →
      ∀ (system : R → Row d) (ρ : G →* Module.End ℝ (Data d))
        (σ : G → Module.End ℝ (Output system)),
        Symmetric system ρ σ → Smeared μ system (transforms M) →
        ∃ u : Data d, Solution system ρ u ∧
          (∀ r p, testedRow (system r) u p = (system r).rhs p) ∧
          (∀ i, d i = 0 → ∀ h f, diagonal u i h f = 0) ∧
          (∀ i h p, diagonal u i h (probe p) = cut u i h p) ∧
          ∀ i h (j : ℕ) (f : Local (d i) → ℂ), ContDiff ℝ ∞ f → HasCompactSupport f →
            -(diagonal u i (h+2*(j:ℤ)) f - diagonal u i h f) =
              ∫ x, omitted u i h j f x := by
  obtain ⟨c,g⟩ := from_array (R:=R) (G:=G) (μ:=μ) V F
  refine ⟨c,?_⟩
  intro M a s system ρ σ b e
  obtain ⟨u,h⟩ := g M a s system ρ σ b e
  exact ⟨u,h,fun r p => (tested_eq _ _ _).trans (h.2.2 r p),singleton_zero u h.1,
    read_probe u,fun i k j _ => signed_omission u i k j⟩

end
end TargetContactJets

#print axioms TargetContactJets.testedRow
#print axioms TargetContactJets.tested_eq
#print axioms TargetContactJets.simultaneous_contacts
