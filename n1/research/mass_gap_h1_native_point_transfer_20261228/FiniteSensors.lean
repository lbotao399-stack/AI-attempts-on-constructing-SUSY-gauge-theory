import D4Bridge.PairSamples

/-! A family of linear equations on a fixed finite-dimensional subspace has a determining subfamily with cardinality bounded by its dimension. -/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace FourierTransform
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

open scoped TensorProduct Classical
variable {V : Type} [AddCommGroup V] [Module ℂ V]
theorem finite_sensors {ι : Type} (W : Submodule ℂ V) [FiniteDimensional ℂ W]
    (L : ι → V →ₗ[ℂ] ℂ) :
    ∃ J : Finset ι, J.card ≤ Module.finrank ℂ W ∧
      ∀ x ∈ W, (∀ i ∈ J, L i x = 0) → ∀ i, L i x = 0 := by
  let f := fun i => (L i).comp W.subtype
  obtain ⟨κ,a,_,hs,hi⟩ := exists_linearIndependent' ℂ f
  have : Finite κ := Cardinal.mk_lt_aleph0_iff.mp
    (lt_of_le_of_lt hi.cardinalMk_le_finrank (Cardinal.nat_lt_aleph0 _))
  letI := Fintype.ofFinite κ
  have hc : Fintype.card κ ≤ Module.finrank ℂ W := by
    simpa only [Module.finrank_linearMap,Module.finrank_self,mul_one] using hi.fintype_card_le_finrank
  refine ⟨Finset.univ.image a, Finset.card_image_le.trans
    ((Finset.card_univ (α := κ)).le.trans hc), ?_⟩
  intro x hx he i
  let z : W := ⟨x,hx⟩
  have h : f i ∈ Submodule.span ℂ (Set.range (f ∘ a)) := by
    rw [hs]
    exact Submodule.subset_span (Set.mem_range_self _)
  change f i z = 0
  generalize f i = u at h ⊢
  induction h using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨j,rfl⟩ := h
    exact he _ (Finset.mem_image_of_mem a (Finset.mem_univ j))
  | zero => rfl
  | add _ _ _ _ h₁ h₂ => simp only [LinearMap.add_apply,h₁,h₂,zero_add]
  | smul _ _ _ h₀ => simp only [LinearMap.smul_apply,h₀,smul_zero]

def sensors {ι : Type} (W : Submodule ℂ V) [FiniteDimensional ℂ W]
    (L : ι → V →ₗ[ℂ] ℂ) := (finite_sensors W L).choose

theorem sensors_detect {ι : Type} {W : Submodule ℂ V} [FiniteDimensional ℂ W]
    {L : ι → V →ₗ[ℂ] ℂ} {x : V} (hx : x ∈ W) (h : ∀ i ∈ sensors W L, L i x = 0) :
    ∀ i, L i x = 0 := (finite_sensors W L).choose_spec.2 x hx h

#print axioms XuGap.NativeSchwartz.finite_sensors
#print axioms XuGap.NativeSchwartz.sensors
#print axioms XuGap.NativeSchwartz.sensors_detect
end XuGap.NativeSchwartz
