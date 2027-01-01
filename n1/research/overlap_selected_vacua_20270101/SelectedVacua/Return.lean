import SelectedVacua.Family
import NativeWindow.Magnetic
import NativeWindow.Ward

/-! Replace a representative without replacing any of its vacuum realizations. Both refinement maps, the Schwinger reading and the value of the square are kept. -/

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
open NativeWindow NativeDelay
variable {tr : Trajectory} {R R' : Renormalization tr} {m : ℕ → ℕ}

theorem refines (a : Alphabet R R') (h : Refinable R) : Refinable R' := by
  intro p c hp hc
  obtain ⟨u,v,hu,hv,S,e⟩ := h p c hp hc
  exact ⟨u,v,hu,hv,S,same_limit (on_sub a (hp.comp hu) (hc.comp hv)) e⟩

theorem return_value (a : Alphabet R R') (s : Selection R) (v : Vacua) (ξ : ℂ)
    (z : Constructed (R'.sub s.p s.c s.hp s.hc) v ξ) :
    Constructed (R.sub s.p s.c s.hp s.hc) v ξ :=
  ⟨(on_sub (NativeWindow.reverse a) s.hp s.hc).transfer z.1,z.2⟩

theorem Family.original (p : Tendsto m atTop atTop) (h : Family (auxiliary X p)) :
    Family X := by
  have a := alphabet_cut P.R p
  refine ⟨refines (NativeWindow.reverse a) h.thin,?_,(NativeWindow.signal X p).mp h.signal⟩
  intro s e
  obtain ⟨v,ξ,z,w⟩ := h.realize ((old P p).symm s) e
  exact ⟨v,ξ,return_value a s v ξ z,w⟩

end SelectedVacua

#print axioms SelectedVacua.refines
#print axioms SelectedVacua.return_value
#print axioms SelectedVacua.Family.original
