import TargetContactJets.Average
import TargetContactJets.Band

/-! A simultaneous equivariant choice at every weight, made from the untruncated momentum identities. Only singleton values need to be integrated. -/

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
def Solution (system : R → Row d) (ρ : G →* Module.End ℝ (Data d)) (u : Data d) :=
  NoSingleton u ∧ (∀ g, ρ g u = u) ∧ ∀ i p, value (system i) u p = (system i).rhs p

theorem common (system : R → Row d) {ρ : G →* Module.End ℝ (Data d)}
    {σ : G → Module.End ℝ (Output system)} (symm : Symmetric system ρ σ)
    {W : Ω → Functions d} (h : Centered μ W)
    (rows : ∀ i, Holds μ W (system i)) :
    ∃ u, Solution system ρ u := by
  obtain ⟨u,z,s⟩ := simultaneously h
  have t : operator system u = target system := by
    funext i p
    rw [operator_apply]
    exact s _ (rows i) p
  refine ⟨average ρ u,keep_zero ρ u (fun g => symm.2.2 g u z),fixed _ _,?_⟩
  intro i p
  rw [← operator_apply, preserve system symm t]
  rfl

theorem from_rows (system : R → Row d) {ρ : G →* Module.End ℝ (Data d)}
    {σ : G → Module.End ℝ (Output system)} (symm : Symmetric system ρ σ)
    {W : Ω → Functions d} (h : Centered μ W)
    (s : ∀ i, ∀ᵐ x ∂μ, ContDiff ℝ ∞ (W x i))
    (e : ∀ i, ∀ᶠ p in 𝓝 (0 : Chart (4*(system i).inputs)),
      ∀ᵐ x ∂μ, raw (system i) (W x) p = (system i).rhs p) :
    ∃ u, Solution system ρ u := by
  refine common system symm h (fun i => near_zero ?_ (e i))
  exact ae_all_iff.mpr fun j => s ((system i).terms j).child

end
end TargetContactJets

#print axioms TargetContactJets.Solution
#print axioms TargetContactJets.common
#print axioms TargetContactJets.from_rows
