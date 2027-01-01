import TargetContactJets.Common
import TargetContactJets.LocalTest

/-! Use untruncated sector equations as local distributions on conserving momenta. No pointwise sector equations or simultaneous exceptional set are postulated. -/

namespace TargetContactJets
noncomputable section
open MeasureTheory Filter Topology
open scoped ContDiff
open TargetGradedClusters TargetPlaneJets
variable {ι : Type*} {d : ι → ℕ}
open scoped ComplexConjugate
variable {R : Type*}
variable {G : Type*} [Group G] [Fintype G]
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
def Smeared (μ : Measure Ω) (system : R → Row d) (W : Ω → Functions d) :=
  ∀ i, ∃ U ∈ 𝓝 (0 : Chart (4*(system i).inputs)),
    Tested μ (fun x p => raw (system i) (W x) p - (system i).rhs p) U

theorem row_germ {W : Ω → Functions d} {r : Row d}
    (s : ∀ᵐ x ∂μ, Smooth r (W x))
    {U : Set (Chart (4*r.inputs))} (h : U ∈ 𝓝 0)
    (b : Tested μ (fun x p => raw r (W x) p - r.rhs p) U) :
    Holds μ W r := by
  have c : ∀ᵐ x ∂μ, Continuous fun p => raw r (W x) p - r.rhs p :=
    s.mono fun x t =>
      (row_smooth _ _ t).continuous.sub (numerical_value r.small).1.continuous
  refine near_zero s ?_
  filter_upwards [eventually_eventually_nhds.mpr h] with p hp
  exact (identify_ae c b hp).mono fun _ a => sub_eq_zero.mp a

theorem from_distributions [IsProbabilityMeasure μ] (system : R → Row d) {ρ : G →* Module.End ℝ (Data d)}
    {σ : G → Module.End ℝ (Output system)} (symm : Symmetric system ρ σ)
    {W : Ω → Functions d} (h : Centered μ W)
    (s : ∀ i, ∀ᵐ x ∂μ, ContDiff ℝ ∞ (W x i)) (e : Smeared μ system W) :
    ∃ u, Solution system ρ u := by
  apply common system symm h
  intro i
  obtain ⟨U,r,b⟩ := e i
  exact row_germ (ae_all_iff.mpr fun j => s ((system i).terms j).child) r b

end
end TargetContactJets

#print axioms TargetContactJets.Smeared
#print axioms TargetContactJets.row_germ
#print axioms TargetContactJets.from_distributions
