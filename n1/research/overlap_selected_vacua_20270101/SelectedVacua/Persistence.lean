import SelectedVacua.Family
import SelectedVacua.Thinning

/-! Selection retains more than one limit. Once the magnetic axes have been fixed, every cofinal refinement still has a further limit. A given limit works on the full cone of its subsequent refinements. -/

noncomputable section

open Filter Topology Set Function
open scoped InnerProductSpace
open GoT GoT.Theory LatticeGap MeasureTheory
namespace SelectedVacua

open LatticeDag LatticeDag.BoundsSplit LatticeDag.Compact
open MagneticVacuum GoT.Theory LatticeGap.Xi LatticeDag.FieldNodes LatticeDag.Split LatticeDag.NameList
open LatticeDag.Construct LatticeOpen
open LatticeDag.RingSplit.FreeModel (freeM)

variable {P : Programme} {op : Selection P.R → Moves} {D : Notes P.tr}
  {X : Xi.Auxiliary P} {n : Names} {o : Ordered.Fields P}
theorem resolve_after (h : Family X) {p c : ℕ → ℕ}
    (hp : StrictMono p) (hc : StrictMono c) (d : Detect X p c) :
    ∃ s : Selection P.R, Detect X s.p s.c ∧ Stable s ∧
      ∃ u v, StrictMono u ∧ StrictMono v ∧ s.p = p ∘ u ∧ s.c = c ∘ v := by
  obtain ⟨u,v,hu,hv,S,e⟩ := h.thin p c hp hc
  let s : Selection P.R := ⟨p ∘ u,c ∘ v,hp.comp hu,hc.comp hv,S,e⟩
  have t : Detect X s.p s.c := detect_sub d hu hv
  exact ⟨s,t,(stable_iff s).mpr (h.realize s t),u,v,hu,hv,rfl,rfl⟩

theorem Family.stable (h : Family X) :
    ∃ s : Selection P.R, Detect X s.p s.c ∧ Stable s := by
  obtain ⟨p,c,hp,hc,d⟩ := h.signal
  obtain ⟨s,t,e,_⟩ := resolve_after h hp hc d
  exact ⟨s,t,e⟩

theorem Family.all_further (h : Family X) :
    ∃ p c : ℕ → ℕ, StrictMono p ∧ StrictMono c ∧
      ∀ u v : ℕ → ℕ, StrictMono u → StrictMono v →
        ∃ s : Selection P.R, Detect X s.p s.c ∧ Stable s ∧
          ∃ r t, StrictMono r ∧ StrictMono t ∧ s.p = (p ∘ u) ∘ r ∧ s.c = (c ∘ v) ∘ t := by
  obtain ⟨p,c,hp,hc,d⟩ := h.signal
  exact ⟨p,c,hp,hc,fun _ _ a b => resolve_after h (hp.comp a) (hc.comp b) (detect_sub d a b)⟩

end SelectedVacua

#print axioms SelectedVacua.resolve_after
#print axioms SelectedVacua.Family.stable
#print axioms SelectedVacua.Family.all_further
