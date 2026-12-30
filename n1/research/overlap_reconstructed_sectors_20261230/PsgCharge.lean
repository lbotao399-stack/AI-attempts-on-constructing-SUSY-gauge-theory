import PsgAverage
import SectorCharge.Leaf

/-!
# Realizing the charge and stress clauses on the same central probability space
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner InvariantClosure
open DominatedState SectorSpectrum SectorValue ChiralValues
open scoped NNReal ENNReal
open LatticeGap LatticeDag LatticeDag.FieldNodes LatticeDag.Sectors
open TopologicalSpace
namespace ReconstructedSectors
variable {T : Theory}

theorem of_decomposition (s : LabelSpaces T) {C : Central T} {F : C.Λ → Sector T}
    (h : Fibres C F) (d : Decomposes (family C F)) : PureFibres C F := by
  refine ⟨h,d.average,?_⟩
  have ops : ∀ᵐ a ∂C.μ, Operators (F a).theory := d.operators
  have u : ∀ᵐ a ∂C.μ, VacuumUnique (F a).theory := d.unique
  filter_upwards [ops,u] with a o v
  have k := laws o.fields o.relativity o.locality
  exact ⟨o.locality,pure k v,SectorSeparable.hilbert k.1 o.fields.field_bound s.dim_finite s.dim_top⟩

theorem charged : ChargeClaim := by
  intro T s t o C
  obtain ⟨F,h,b,a⟩ := sectors s t o.fields o.relativity o.locality C
  obtain ⟨q,qb,k⟩ := SectorCharge.sectorCharges T s t o
    (fun v u α => charges_fixed { o.charges with } v u α) C F h
  let Q : C.Λ → Sector T := fun x => recharge (F x) (q x) (qb x)
  have fd : ∀ᵐ x ∂C.μ, Fields (Q x).theory := h.fields.mono fun _ r => { r with }
  have rl : ∀ᵐ x ∂C.μ, Relativity (Q x).theory := h.relativity.mono fun _ r => { r with }
  have hf : Fibres C Q := ⟨h.value,fd,rl,h.bounded⟩
  have av : Averages (family C Q) := b
  have sp := rl.mono fun _ r => r.spectrum
  have d : Decomposes (family C Q) := by
    refine ⟨av,?_,a.mono fun _ u => u.2.1.2.1,h.bounded⟩
    change ∀ᵐ x ∂C.μ, Operators (Q x).theory
    filter_upwards [fd,rl,k,locality_descends s o.fields o.locality av fd sp,
      stress_descends s o.fields o.stress av fd sp] with x e f g i j
    exact ⟨e,i,f,g.charges e.vacuum_trans,j⟩
  exact ⟨Q,of_decomposition s hf d,d⟩

#print axioms ReconstructedSectors.of_decomposition
#print axioms ReconstructedSectors.charged
end ReconstructedSectors
