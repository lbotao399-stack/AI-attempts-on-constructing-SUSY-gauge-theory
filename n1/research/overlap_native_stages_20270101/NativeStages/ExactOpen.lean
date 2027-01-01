import NativeStages.Attainable

/-! The complete attainable set is unchanged, including the joint graph of choices. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix
open GoT LatticeGap
open LatticeDag LatticeDag.BoundsSplit LatticeDag.Ordered LatticeDag.OneMap
open WeightTurn (window window_fixes window_dim)
open NativeDelay (truncate Rising window_small window_cap window_refl window_parity)
open NativeWindow LatticeDag.FieldNodes LatticeDag.Construct LatticeDag.Split LatticeOpen
open LatticeDag.NameList LatticeGap.Xi
namespace NativeStages

open IndexRoot
theorem open_iff (avg : Bool) (w : Observations) :
    Attainable TurnOpen avg w ↔ Attainable StageOpen avg w := by
  constructor
  · rintro ⟨P,op,B,X,n,o,e,a,r,l,q,h⟩
    exact ⟨P,op,B,X,n,o,e,a,r,l,q,restrict_open h⟩
  · rintro ⟨P,op,B,X,n,o,e,a,r,l,q,h⟩
    obtain ⟨m,t,v⟩ := h.supply r.respects q.maps
    exact ⟨program P m t.2.2,moves (P := P) t.2.2 op,notes B m,
      auxiliary X t.2.2,n,fields o t.2.2,
      (same_observations (P := P) (B := B) (X := X) (op := op) (names := n) t.2.2).trans e,
      a,r.preserve t,l,quarters m q,v⟩

end NativeStages

#print axioms NativeStages.open_iff
