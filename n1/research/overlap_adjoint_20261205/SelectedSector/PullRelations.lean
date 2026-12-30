import SelectedSector.Orders

/-! A finite-dimensional approximating space for one radial
order pulls back through any faithful field chart. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000

variable {W V I : Type} [AddCommGroup W] [Module ℂ W] [AddCommGroup V] [Module ℂ V]
    (e : V ≃ₗ[ℂ] W) {p : Separated I V} {p₀ : Separated I W} {z : ℕ → I → ℂ}
    {r : ℕ → ℝ}

theorem ProbeRelations.transport (read : ∀ i v, p.eval i v = p₀.eval i (e v))
    (h : ProbeRelations p₀ z) : ProbeRelations p z := by
  obtain ⟨E,hE,Y,hy⟩ := relation_iff.mp h
  letI := hE
  let Y' (n : ℕ) : E.map e.symm.toLinearMap := ⟨e.symm (Y n),_,(Y n).property,rfl⟩
  refine relation_iff.mpr ⟨_,inferInstance,Y',fun i => ?_⟩
  simp only [read,Y',LinearEquiv.apply_symm_apply]
  exact hy i

theorem AllOrders.transport (read : ∀ i v, p.eval i v = p₀.eval i (e v))
    (h : AllOrders p₀ r z) : AllOrders p r z := by
  intro j
  obtain ⟨k,hk,a⟩ := h j
  exact ⟨k,hk,a.transport e read⟩

#print axioms XuGap.SelectedSector.ProbeRelations.transport
#print axioms XuGap.SelectedSector.AllOrders.transport
end XuGap.SelectedSector
