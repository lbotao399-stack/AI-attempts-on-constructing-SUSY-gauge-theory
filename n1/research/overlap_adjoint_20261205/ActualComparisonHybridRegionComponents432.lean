import Paper.Step02
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-! Fresh literal MID changed-region core on the actual Paper
positive stored-link coordinate. The historical module of this
name is not available in the reviewed tree; we re-enter its
documented original rule from the exact tracked adjacency
consumers and Paper.plaquette definition, not claim byte equality
to the absent module. Every potential declared link is kept
irrespective of its numeric value. Adjacent means a common link
endpoint or a common actual plaquette. The chronological hybrid
updates precisely the regions whose fixed rank precedes stage. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Paper
variable {N:ℕ+}{k:ℕ}
local instance : NeZero N.val:=⟨N.ne_zero⟩
abbrev ActualMidStoredLink432(N:ℕ+):Type:=Paper.Lattice N×Fin 4

def actualMidLinkEndSites432(e:ActualMidStoredLink432 N):Finset (Paper.Lattice N):=
  {e.1,e.1+Paper.unitStep e.2}

def actualMidPlaquetteStoredLinks432(x:Paper.Lattice N)(i j:Fin 4):
    Finset (ActualMidStoredLink432 N):=
  {(x,i),(x+Paper.unitStep i,j),(x,j),(x+Paper.unitStep j,i)}

def actualMidChangedRegionGraph432(C:Finset (ActualMidStoredLink432 N)):SimpleGraph C where
  Adj e f:=e≠f∧
    ((∃x,x∈actualMidLinkEndSites432 e.val∧x∈actualMidLinkEndSites432 f.val)∨
      ∃x i j,e.val∈actualMidPlaquetteStoredLinks432 x i j∧
        f.val∈actualMidPlaquetteStoredLinks432 x i j)
  symm:=by
    intro e f h
    refine ⟨Ne.symm h.1,?_⟩
    rcases h.2 with ⟨x,he,hf⟩|⟨x,i,j,he,hf⟩
    · exact Or.inl ⟨x,hf,he⟩
    · exact Or.inr ⟨x,i,j,hf,he⟩
  loopless:=fun _ h=>h.1 rfl

def actualMidRegionOf432(C:Finset (ActualMidStoredLink432 N))
    (order:(actualMidChangedRegionGraph432 C).ConnectedComponent≃Fin k)
    (e:ActualMidStoredLink432 N):Option (Fin k):=
  if h:e∈C then some (order ((actualMidChangedRegionGraph432 C).connectedComponentMk ⟨e,h⟩)) else none

theorem actualMidRegionOf_none432(C:Finset (ActualMidStoredLink432 N))
    (order:(actualMidChangedRegionGraph432 C).ConnectedComponent≃Fin k)
    (e:ActualMidStoredLink432 N):
    actualMidRegionOf432 C order e=none↔e∉C:=by
  classical
  unfold actualMidRegionOf432
  split <;> simp_all

def actualHybridMidField432(X V:Paper.GaugeField N)
    (regionOf:ActualMidStoredLink432 N→Option (Fin k))(stage:ℕ):Paper.GaugeField N:=
  fun e=>match regionOf e with
    | none=>X e
    | some i=>if i.val<stage then V e else X e

theorem actualHybridMidField_successive_eq432(X V:Paper.GaugeField N)
    (regionOf:ActualMidStoredLink432 N→Option (Fin k))(j:Fin k)
    (e:ActualMidStoredLink432 N)(h:regionOf e≠some j):
    actualHybridMidField432 X V regionOf (j.val+1) e=
      actualHybridMidField432 X V regionOf j.val e:=by
  unfold actualHybridMidField432
  cases he:regionOf e with
  | none=>rfl
  | some i=>
    have hi:i≠j:=by intro hij; subst i; simp_all
    have hv:i.val≠j.val:=fun h0=>hi (Fin.ext h0)
    have hiff:i.val<j.val+1↔i.val<j.val:=by omega
    simp [hiff]

theorem actualHybridMidPlaquette_unchanged432(X V:Paper.GaugeField N)
    (regionOf:ActualMidStoredLink432 N→Option (Fin k))(stage:ℕ)
    (x:Paper.Lattice N)(i j:Fin 4)
    (h:∀e∈actualMidPlaquetteStoredLinks432 x i j,regionOf e=none):
    Paper.plaquette (actualHybridMidField432 X V regionOf stage) x i j=
      Paper.plaquette X x i j:=by
  unfold Paper.plaquette actualHybridMidField432
  rw [h (x,i) (by simp [actualMidPlaquetteStoredLinks432]),
    h (x+Paper.unitStep i,j) (by simp [actualMidPlaquetteStoredLinks432]),
    h (x,j) (by simp [actualMidPlaquetteStoredLinks432]),
    h (x+Paper.unitStep j,i) (by simp [actualMidPlaquetteStoredLinks432])]
  rfl

theorem actualHybridMidPlaquette_endpoint432(X V:Paper.GaugeField N)
    (regionOf:ActualMidStoredLink432 N→Option (Fin k))(stage:ℕ)
    (x:Paper.Lattice N)(i j:Fin 4)(r:Fin k)
    (hn:∀e,regionOf e=none→X e=V e)
    (hr:∀e∈actualMidPlaquetteStoredLinks432 x i j,regionOf e=none∨regionOf e=some r):
    Paper.plaquette (actualHybridMidField432 X V regionOf stage) x i j=
      if r.val<stage then Paper.plaquette V x i j else Paper.plaquette X x i j:=by
  have he:∀e∈actualMidPlaquetteStoredLinks432 x i j,
      actualHybridMidField432 X V regionOf stage e=
        if r.val<stage then V e else X e:=by
    intro e h
    rcases hr e h with h0|h0
    · simp [actualHybridMidField432,h0,hn e h0]
    · simp [actualHybridMidField432,h0]
  unfold Paper.plaquette
  rw [he (x,i) (by simp [actualMidPlaquetteStoredLinks432]),
    he (x+Paper.unitStep i,j) (by simp [actualMidPlaquetteStoredLinks432]),
    he (x,j) (by simp [actualMidPlaquetteStoredLinks432]),
    he (x+Paper.unitStep j,i) (by simp [actualMidPlaquetteStoredLinks432])]
  split <;> simp_all

end Step17Source.Occupied.Marked
