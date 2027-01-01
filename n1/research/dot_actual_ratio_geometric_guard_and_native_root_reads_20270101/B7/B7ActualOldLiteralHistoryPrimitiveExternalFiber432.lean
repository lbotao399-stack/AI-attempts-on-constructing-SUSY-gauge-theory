import B7ActualOldColorPathExternalFiberGeometry432
import ActualOldHistoryPhysicalStationary432
import ActualOldHistorySymmetricPhysicalBand432
import ActualOccupiedFirstBareColourBank432
import ActualOccupiedPhysicalWickPrimitiveBank432

/-! Actual direct old measured incoming graph and chosen
symmetric band external-spin path geometry. The final spin
push contains the old spin labels even for arbitrary old Key.
No selected numeric coefficient equality. Source-only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
noncomputable section
variable {N M:ℕ+}{Read:Type}

def actualOldHistoryPhysicalStationaryIncomingExternal432
    (G:ActualOldHistoryPhysicalStationary432 N)(s:ActualSmoothOccupiedStep)
    (X:Paper.GaugeField N)(cut:Paper.Lattice N)
    (readX:ActualStationaryLink N→List Read)(a:ℝ):
    ActualOldColorPathExternalFiber432 (G.incomingBank s X cut readX a)
      Prod.fst Prod.fst where
  shape i i' j j' hi hj:=by
    rcases i with ⟨x,s⟩
    rcases i' with ⟨x',s'⟩
    rcases j with ⟨y,u⟩
    rcases j' with ⟨y',u'⟩
    change x=x' at hi
    change y=y' at hj
    subst x'; subst y'
    exact Equiv.refl _
  sameRead i i' j j' hi hj p:=by
    rcases i with ⟨x,s⟩
    rcases i' with ⟨x',s'⟩
    rcases j with ⟨y,u⟩
    rcases j' with ⟨y',u'⟩
    change x=x' at hi
    change y=y' at hj
    subst x'; subst y'
    rfl
  sameLift i i' j j' hi hj p:=by
    rcases i with ⟨x,s⟩
    rcases i' with ⟨x',s'⟩
    rcases j with ⟨y,u⟩
    rcases j' with ⟨y',u'⟩
    change x=x' at hi
    change y=y' at hj
    subst x'; subst y'
    rfl
  sameWeight i i' j j' hi hj p:=by
    rcases i with ⟨x,s⟩
    rcases i' with ⟨x',s'⟩
    rcases j with ⟨y,u⟩
    rcases j' with ⟨y',u'⟩
    change x=x' at hi
    change y=y' at hj
    subst x'; subst y'
    rfl

/-- Actual chosen symmetric projection, full physical H and reality
average. The new endpoint spins enter only numerical Pin entries. -/
def actualOldHistorySymmetricProjectionExternal432
    (hs:List ActualSmoothOccupiedStep)(U:Paper.GaugeField N)
    (cut:Paper.Lattice N)(η K:ℝ)
    (readMap:(Paper.Lattice N×Fin 4)→List Read)(stride:ℕ)(a:ℝ):
    ActualOldColorPathExternalFiber432
      (actualOldHistorySymmetricProjectionBank432 hs U cut η K readMap stride a)
      Prod.fst Prod.fst where
  shape i i' j j' hi hj:=by
    rcases i with ⟨x,s⟩
    rcases i' with ⟨x',s'⟩
    rcases j with ⟨y,u⟩
    rcases j' with ⟨y',u'⟩
    change x=x' at hi
    change y=y' at hj
    subst x'; subst y'
    exact Equiv.refl _
  sameRead i i' j j' hi hj p:=by
    rcases i with ⟨x,s⟩
    rcases i' with ⟨x',s'⟩
    rcases j with ⟨y,u⟩
    rcases j' with ⟨y',u'⟩
    change x=x' at hi
    change y=y' at hj
    subst x'; subst y'
    rfl
  sameLift i i' j j' hi hj p:=by
    rcases i with ⟨x,s⟩
    rcases i' with ⟨x',s'⟩
    rcases j with ⟨y,u⟩
    rcases j' with ⟨y',u'⟩
    change x=x' at hi
    change y=y' at hj
    subst x'; subst y'
    rfl
  sameWeight i i' j j' hi hj p:=by
    rcases i with ⟨x,s⟩
    rcases i' with ⟨x',s'⟩
    rcases j with ⟨y,u⟩
    rcases j' with ⟨y',u'⟩
    change x=x' at hi
    change y=y' at hj
    subst x'; subst y'
    rfl

/-- Literal smooth column, including zero coefficients from its
spin-diagonal endpoint test. Same numbered physical box paths. -/
def actualOldSmoothColorColumnExternal432
    (L:ℕ)(V:Paper.GaugeField N)(cut:Paper.Lattice N)
    (readMap:(Paper.Lattice N×Fin 4)→List Read)(stride:ℕ)(a:ℝ):
    ActualOldColorPathExternalFiber432
      (actualSmoothColorColumnBank (N:=N)(M:=M) L V cut readMap stride a)
      Prod.fst Prod.fst where
  shape i i' j j' hi hj:=by
    rcases i with ⟨x,s⟩
    rcases i' with ⟨x',s'⟩
    rcases j with ⟨y,u⟩
    rcases j' with ⟨y',u'⟩
    change x=x' at hi
    change y=y' at hj
    subst x'; subst y'
    exact Equiv.refl _
  sameRead i i' j j' hi hj p:=by
    rcases i with ⟨x,s⟩
    rcases i' with ⟨x',s'⟩
    rcases j with ⟨y,u⟩
    rcases j' with ⟨y',u'⟩
    change x=x' at hi
    change y=y' at hj
    subst x'; subst y'
    rfl
  sameLift i i' j j' hi hj p:=by
    rcases i with ⟨x,s⟩
    rcases i' with ⟨x',s'⟩
    rcases j with ⟨y,u⟩
    rcases j' with ⟨y',u'⟩
    change x=x' at hi
    change y=y' at hj
    subst x'; subst y'
    rfl
  sameWeight i i' j j' hi hj p:=by
    rcases i with ⟨x,s⟩
    rcases i' with ⟨x',s'⟩
    rcases j with ⟨y,u⟩
    rcases j' with ⟨y',u'⟩
    change x=x' at hi
    change y=y' at hj
    subst x'; subst y'
    rfl

/-- Constant physical spin blocks include the actual all-spin
matrix, without changing the common Unit path. -/
def actualOldColorSpinBlockExternal432
    (T:Matrix (Fin 4) (Fin 4) ℂ):
    ActualOldColorPathExternalFiber432
      (actualColorSpinBlock (N:=N)(Read:=Read) T)
      Prod.fst Prod.fst where
  shape i i' j j' hi hj:=by
    rcases i with ⟨x,s⟩
    rcases i' with ⟨x',s'⟩
    rcases j with ⟨y,u⟩
    rcases j' with ⟨y',u'⟩
    change x=x' at hi
    change y=y' at hj
    subst x'; subst y'
    exact Equiv.refl _
  sameRead i i' j j' hi hj p:=by
    rcases i with ⟨x,s⟩
    rcases i' with ⟨x',s'⟩
    rcases j with ⟨y,u⟩
    rcases j' with ⟨y',u'⟩
    change x=x' at hi
    change y=y' at hj
    subst x'; subst y'
    rfl
  sameLift i i' j j' hi hj p:=by
    rcases i with ⟨x,s⟩
    rcases i' with ⟨x',s'⟩
    rcases j with ⟨y,u⟩
    rcases j' with ⟨y',u'⟩
    change x=x' at hi
    change y=y' at hj
    subst x'; subst y'
    rfl
  sameWeight i i' j j' hi hj p:=by
    rcases i with ⟨x,s⟩
    rcases i' with ⟨x',s'⟩
    rcases j with ⟨y,u⟩
    rcases j' with ⟨y',u'⟩
    change x=x' at hi
    change y=y' at hj
    subst x'; subst y'
    rfl

/-- Repaired same-level bare group physical H/T/D block. Preserve
all literal lifts and physical hull reads; do not test coefficient. -/
def actualOldBarePhysicalBlockExternal432
    (A:Paper.FieldOp N)(rad:ℕ)
    (readMap:(Paper.Lattice N×Fin 4)→List Read)(stride:ℕ)(a:ℝ):
    ActualOldColorPathExternalFiber432
      (actualBarePhysicalBlockBank A rad readMap stride a)
      Prod.fst Prod.fst where
  shape i i' j j' hi hj:=by
    rcases i with ⟨x,s⟩
    rcases i' with ⟨x',s'⟩
    rcases j with ⟨y,u⟩
    rcases j' with ⟨y',u'⟩
    change x=x' at hi
    change y=y' at hj
    subst x'; subst y'
    exact Equiv.refl _
  sameRead i i' j j' hi hj p:=by
    rcases i with ⟨x,s⟩
    rcases i' with ⟨x',s'⟩
    rcases j with ⟨y,u⟩
    rcases j' with ⟨y',u'⟩
    change x=x' at hi
    change y=y' at hj
    subst x'; subst y'
    rfl
  sameLift i i' j j' hi hj p:=by
    rcases i with ⟨x,s⟩
    rcases i' with ⟨x',s'⟩
    rcases j with ⟨y,u⟩
    rcases j' with ⟨y',u'⟩
    change x=x' at hi
    change y=y' at hj
    subst x'; subst y'
    rfl
  sameWeight i i' j j' hi hj p:=by
    rcases i with ⟨x,s⟩
    rcases i' with ⟨x',s'⟩
    rcases j with ⟨y,u⟩
    rcases j' with ⟨y',u'⟩
    change x=x' at hi
    change y=y' at hj
    subst x'; subst y'
    rfl

end
end Step17Source.Occupied.Marked
