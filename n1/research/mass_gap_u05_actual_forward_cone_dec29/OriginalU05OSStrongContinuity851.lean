import XuGap.OriginalU05OSCompletedSemigroup851
open Filter Topology UniformSpace
namespace XuGap.NativeSchwartz
noncomputable section
variable {V : Type*} [SeminormedAddCommGroup V] [InnerProductSpace ℂ V]
variable (T : NNReal → V →ₗ[ℂ] V) (hC : ∀ t x, ‖T t x‖ ≤ ‖x‖)

theorem originalU05OSStrongContinuity851
    (hW : ∀ v : V, Tendsto (fun t => T t v) (𝓝 0) (𝓝 v))
    (x : Completion V) :
    Tendsto (fun t => originalU05OSCompletedSemigroup851 T hC t x) (𝓝 0) (𝓝 x) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hDense := Completion.denseRange_coe (α:=V)
  obtain ⟨u,hu,hxu⟩ := Metric.mem_closure_iff.mp (hDense x) (ε/3) (by positivity)
  obtain ⟨v,rfl⟩ := hu
  have hv : ‖x-(v:Completion V)‖ < ε/3 := by
    rwa [dist_eq_norm] at hxu
  have he : ∀ᶠ t in 𝓝 (0:NNReal), ‖T t v-v‖ < ε/3 := by
    have h := (Metric.tendsto_nhds.mp (hW v)) (ε/3) (by positivity)
    simpa only [dist_eq_norm] using h
  filter_upwards [he] with t ht
  rw [dist_eq_norm]
  let A := originalU05OSCompletedSemigroup851 T hC t
  have hb : ‖A (x-(v:Completion V))‖ ≤ ‖x-(v:Completion V)‖ :=
    originalU05OSCompletedOperator_bound851 (T t) (hC t) _
  have hmid : ‖A (v:Completion V)-(v:Completion V)‖ < ε/3 := by
    change ‖originalU05OSCompletedSemigroup851 T hC t (v:Completion V)-(v:Completion V)‖ < ε/3
    rw [originalU05OSCompletedSemigroup_coe851,←Completion.coe_sub,Completion.norm_coe]
    exact ht
  change ‖A x-x‖ < ε
  rw [show A x-x = (A (x-(v:Completion V)))+(A (v:Completion V)-(v:Completion V))+((v:Completion V)-x) by rw [map_sub]; abel]
  apply (norm_add_le _ _).trans_lt
  rw [norm_sub_rev (v:Completion V) x]
  exact (add_le_add_right (norm_add_le _ _) _).trans_lt (by linarith)

#print axioms originalU05OSStrongContinuity851
end
end XuGap.NativeSchwartz
