import FdLayerExtend
import FdLayerSpan
import ToVStable

/-!
# A reflected one-layer integral sends a local tail to a local vector
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap ENNReal
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant
open MixedVacuum VacuumCorner
open SectorValue InsertionEstimate WordEstimate ChiralValues
open scoped NNReal
open WordShift
namespace FieldReconstruction


theorem layer_member : LayerClaim := by
  intro T I B C E K J A F c s g r q d z b u h hu
  obtain ⟨τ,V,f,-,o⟩ := h
  have a (i : I) : ⟪(E i : T.H),(E b : T.H)⟫_ℂ = ∫ t, layerEntry C J τ V f u i t :=
    (g i b).trans (o i)
  have k := layer_extend B q d c (E u) (E b) (layer_span s r q d _ a)
  apply EuclideanTotal.orthogonal
  intro w hw
  obtain ⟨v,hv,p⟩ := z.2 w hw
  refine tendsto_nhds_unique (p.inner (tendsto_const_nhds (x := (E b : T.H)))) ?_
  refine tendsto_const_nhds.congr fun n => ?_
  rw [k (v n),layer_off z τ V f hu (hv n)]
  simp

theorem ordered_members : OrderedClaim := by
  intro T I B C E K J A F c s g r q d z e D a h
  obtain ⟨rank,m⟩ := h
  intro b hb
  induction b using WellFounded.induction (measure rank).wf with
  | h b ih =>
    rcases m b hb with rfl | ⟨u,hu,lt,step⟩
    · rw [a]
      exact EuclideanTotal.vacuum (withField T F)
    exact layer_member B C E K J A F c s g r q d z b u step (ih u lt hu)

#print axioms FieldReconstruction.layer_member
#print axioms FieldReconstruction.ordered_members
end FieldReconstruction
