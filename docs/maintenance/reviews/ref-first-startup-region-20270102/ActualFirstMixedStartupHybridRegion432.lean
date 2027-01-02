import ActualFirstMixedHeldKResidue432
import ActualOldSelectedHybridDuhamelRegion432
import ActualOldSameBareDuhamelPath432

/-! Startup same-level restoration is REPAIRED -> RAW,
not the later ordinary X -> Vstar comparison order. Raw
hard-fine hybrids are formed before the true two-child
retained link map. Source candidate. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Reindex
open XuGap.ActualFiniteSU2OverlapU01
open scoped Classical BigOperators
variable {N:ℕ+}{Read:Type}{q:ℕ}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero (N*2).val:=⟨(N*2).ne_zero⟩

/-- True ordered initial flag group choice from complete
raw repair-window incidence. Group index is the original
priority order, not a new selection by value difference. -/
def actualFirstRawRegionFromFlags432 {Flag:Type}
    (windowFlags:FineLink N→Finset Flag)(group:Flag→Fin q)(e:FineLink N):Option (Fin q):=
  if h:(windowFlags e).Nonempty then some (group (Classical.choose h)) else none

def actualFirstStartupRawRestored432(region:FineLink N→Option (Fin q))
    (stage:ℕ)(e:FineLink N):Bool:=
  match region e with
  | none=>false
  | some j=>decide (j.val<stage)

def actualFirstStartupRawHybrid432(U Ustar:Paper.GaugeField (N*2))
    (region:FineLink N→Option (Fin q))(stage:ℕ):Paper.GaugeField (N*2):=
  fun e=>if actualFirstStartupRawRestored432 region stage e then U e else Ustar e

theorem actualFirstStartupRawHybridZero432(U Ustar:Paper.GaugeField (N*2))
    (region:FineLink N→Option (Fin q)):
    actualFirstStartupRawHybrid432 U Ustar region 0=Ustar:=by
  funext e
  cases h:region e <;> simp [actualFirstStartupRawHybrid432,actualFirstStartupRawRestored432,h]

theorem actualFirstStartupRawHybridFinal432(U Ustar:Paper.GaugeField (N*2))
    (region:FineLink N→Option (Fin q))(hNone:∀e,region e=none→U e=Ustar e):
    actualFirstStartupRawHybrid432 U Ustar region q=U:=by
  funext e
  cases h:region e with
  | none=>simp [actualFirstStartupRawHybrid432,actualFirstStartupRawRestored432,h,hNone e h]
  | some j=>simp [actualFirstStartupRawHybrid432,actualFirstStartupRawRestored432,h,j.isLt]

def actualFirstStartupRetainedHybrid432(U Ustar:Paper.GaugeField (N*2))
    (region:FineLink N→Option (Fin q))(stage:ℕ):Paper.GaugeField N:=
  Paper.fermionLinks (actualFirstStartupRawHybrid432 U Ustar region stage)

/-- Every inspected retained link inherits BOTH true child
repair windows and all original membership/priority/negative
read records. A restored child also uses its actual raw
stored read; the repair windows are mandatory lookup metadata
at every inspected link, not a separate factor or draw. -/
def actualFirstStartupHybridRead432
    (region:FineLink N→Option (Fin q))(stage:ℕ)
    (readVs:CoarseLink N→List Read)(query rawRead:FineLink N→List Read)
    (e:CoarseLink N):List Read:=
  readVs e++query (firstLink N e)++query (secondLink N e)++
    (if actualFirstStartupRawRestored432 region stage (firstLink N e)
       then rawRead (firstLink N e) else [])++
    (if actualFirstStartupRawRestored432 region stage (secondLink N e)
       then rawRead (secondLink N e) else [])

/-- Actual SAME retained bare sign part as startup P*,
identity component removed exactly. No later centered fine
cut/soft transfer or AP second transport. -/
def actualFirstStartupHybridSignBank432
    (cutN:Paper.Lattice N)(U Ustar:Paper.GaugeField (N*2))
    (region:FineLink N→Option (Fin q))(stage:ℕ)
    (readVs:CoarseLink N→List Read)(query rawRead:FineLink N→List Read)(a:ℝ):
    ActualCountableColorPath (SpinSite N) (SpinSite N) Read:=
  actualOldSameBareSignPartBank432 cutN
    (actualFirstStartupRetainedHybrid432 U Ustar region stage)
    (actualFirstStartupHybridRead432 region stage readVs query rawRead) 1 a

variable (cutN:Paper.Lattice N)(U Ustar:Paper.GaugeField (N*2))
variable (region:FineLink N→Option (Fin q))(j:Fin q)
variable (readVs:CoarseLink N→List Read)(query rawRead:FineLink N→List Read)(a:ℝ)
local notation "Hs" => actualFirstStartupHybridSignBank432 cutN U Ustar region
local notation "New" => Hs (j.val+1) readVs query rawRead a
local notation "Old" => Hs j.val readVs query rawRead a
variable (keep:∀i l,Finset (New.Path i l))

def actualFirstStartupRegionNewest432:
    ActualOldResolvedPath432 (Slot N.val) (Slot N.val) Read:=
  actualOldResolvedColorPath432 New keep
    (actualOldStartupSlotEquiv432 cutN) (actualOldStartupSlotEquiv432 cutN)

def actualFirstStartupRegionOlder432:
    ActualOldResolvedPath432 (Slot N.val) (Slot N.val) Read:=
  actualOldResolvedColorChartPath432 New Old (fun _ _=>Equiv.refl _) keep
    (actualOldStartupSlotEquiv432 cutN) (actualOldStartupSlotEquiv432 cutN)

end Step17Source.Occupied.Marked
