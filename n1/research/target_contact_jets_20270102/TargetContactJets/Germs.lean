import TargetContactJets.Equations

/-! Convert a pointwise almost-everywhere statement near zero into the ray germs used by the solver. The exceptional set can depend on the momentum. -/

namespace TargetContactJets
noncomputable section
open MeasureTheory Filter Topology
open scoped ContDiff
open TargetGradedClusters TargetPlaneJets
variable {ι : Type*} {d : ι → ℕ} {m : ℕ}
open scoped ComplexConjugate
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
theorem dense_test {X : Type*} [TopologicalSpace X]
    {B : Set X} [TopologicalSpace.SeparableSpace B] (d : Set.Nonempty B) {f : Ω → X → ℂ} {g : X → ℂ}
    (a : ∀ᵐ x ∂μ, Continuous (f x)) (b : Continuous g)
    (h : ∀ p ∈ B, ∀ᵐ x ∂μ, f x p = g p) :
    ∀ᵐ x ∂μ, Set.EqOn (f x) g B := by
  haveI : Nonempty B := d.to_subtype
  obtain ⟨v,dv⟩ := TopologicalSpace.exists_dense_seq B
  have s : ∀ᵐ x ∂μ, ∀ i, f x (v i) = g (v i) := ae_all_iff.mpr fun i => h _ (v i).property
  filter_upwards [s,a] with x z y
  have r := dv.equalizer (y.comp continuous_subtype_val) (b.comp continuous_subtype_val)
    (funext z)
  intro p hp
  exact congrFun r ⟨p,hp⟩

theorem near_zero {W : Ω → Functions d} {r : Row d}
    (a : ∀ᵐ x ∂μ, Smooth r (W x))
    (b : ∀ᶠ p in 𝓝 (0 : Chart (4*r.inputs)), ∀ᵐ x ∂μ, raw r (W x) p = r.rhs p) :
    Holds μ W r := by
  obtain ⟨δ,hδ,h⟩ := Metric.eventually_nhds_iff.mp b
  have z := dense_test (μ:=μ) (B:=Metric.ball 0 δ) (f:=fun x => raw r (W x)) (g:=r.rhs)
    ⟨0,Metric.mem_ball_self hδ⟩ (a.mono fun _ s => (row_smooth r _ s).continuous)
    (numerical_value r.small).1.continuous (fun p e => h e)
  refine ⟨a,fun p => ?_⟩
  filter_upwards [z] with x e
  have v : Tendsto (fun t : ℝ => t • p) (𝓝 0) (𝓝 0) := by
    have hc : Continuous (fun t : ℝ => t • p) := by fun_prop
    have ht : Tendsto (fun t : ℝ => t • p) (𝓝 0) (𝓝 ((0:ℝ) • p)) := hc.tendsto _
    rwa [zero_smul] at ht
  exact (v.eventually (Metric.ball_mem_nhds _ hδ)).mono fun _ t => e t

end
end TargetContactJets

#print axioms TargetContactJets.dense_test
#print axioms TargetContactJets.near_zero
