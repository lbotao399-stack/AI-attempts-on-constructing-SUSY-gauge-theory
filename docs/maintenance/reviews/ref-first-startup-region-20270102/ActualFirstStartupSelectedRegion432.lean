import ActualFirstStartupDuhamelTermRoster432

/-! Literal actual same-level selected first startup region
adapter; complete finite ordered terms from the SAME kept
newest/older sign labels. Source candidate. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Reindex
open XuGap.ActualFiniteSU2OverlapU01
open scoped Classical BigOperators
variable {N:ℕ+}{Read:Type}{q:ℕ}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero (N*2).val:=⟨(N*2).ne_zero⟩
variable (cutN:Paper.Lattice N)(U Ustar:Paper.GaugeField (N*2))
variable (region:FineLink N→Option (Fin q))(j:Fin q)
variable (readVs:CoarseLink N→List Read)(query rawRead:FineLink N→List Read)(a:ℝ)
local notation "H" => actualFirstStartupHybridSignBank432 cutN U Ustar region
variable (keep:∀i l,Finset ((H (j.val+1) readVs query rawRead a).Path i l))
variable (guard:List Read)

/-- Actual original single region complete finite term
bank. The original same-bare coefficient worker supplies
both CAR ad branches, shared ordered simplex and P4. -/
def actualFirstStartupSelectedRegion432(adBound orderBound:ℕ):
    ActualOldSelectedDuhamelRegion432 (Slot N.val) Read:=
  let plus:=actualFirstStartupRegionNewest432 cutN U Ustar region j readVs query rawRead a keep
  let minus:=actualFirstStartupRegionOlder432 cutN U Ustar region j readVs query rawRead a keep
  ⟨plus.bank,minus.bank,plus.reads,minus.reads,fun _ _=>Equiv.refl _,
    (actualFirstStartupDuhamelTermKeep432 plus.bank adBound orderBound).toList,guard⟩

end Step17Source.Occupied.Marked

noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Reindex
open XuGap.Sprint19 XuGap.ActualFiniteSU2OverlapU01
  XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualRepairRectCuts432
  XuGap.ActualRepairInstructionOrbit851 XuGap.ActualRepairReferenceCell851
  XuGap.ActualRepairReferenceSchedule851
open scoped Classical BigOperators
variable {N M:ℕ+}{I R:Type}[Fintype I][DecidableEq I][Nonempty I][Fintype R]
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : NeZero (N*2).val:=⟨(N*2).ne_zero⟩
local instance : Fintype PhysicalSignedTagGroup:=Fintype.ofFinite _
local instance (k:ℕ):DecidableEq (RecordDisplacement k):=Classical.decEq _
local instance : NeZero (384*(N*2).val):=⟨by have hh:0<(N*2).val:=by positivity;omega⟩
variable (A:ActualFirstHeldPhysicalCoordinates N I R)
variable (cutN:Paper.Lattice N)(HF:ℕ)
variable (ξF:DisplacementFields (n:=(N*2).val) (384*(1000*HF))×ScaledMarks (N*2).val PhysicalSignedTagGroup)
variable (cubesF:Finset (PeriodicRect432 (N*2).val HF))
variable (GF:ActualPeriodicStratificationReceipt432 (1000*HF) ξF cubesF)
local notation "CF" => actualPeriodicCellComplex432 (1000*HF) ξF cubesF GF
variable (gf:Site (N*2).val→SU2)(aF:ℝ)(RF:ℕ→ℝ)(netF:Finset SU2)
variable (guardsVs:(Paper.Lattice N×Fin 4)→List (ActualOutputDecoratedRead N M))
variable (z:A.used→ℝ)
local notation "U" => actualNativeFieldToPaper (N*2) A.cut (A.rawNative z)
local notation "Us" => actualNativeFieldToPaper (N*2) A.cut
  (actualFirstMixedKRepairedFine432 A HF ξF cubesF GF gf aF RF netF z)
local notation "Vread" => actualFirstLiteralVstarReadMap432 HF CF A.cut guardsVs
variable {q:ℕ}{Flag:Type}
variable (windowFlags:FineLink N→Finset Flag)(group:Flag→Fin q)
local notation "Reg" => actualFirstRawRegionFromFlags432 windowFlags group
variable (query rawRead:FineLink N→List (ActualOutputDecoratedRead N M))(a:ℝ)
variable (guard:Fin q→List (ActualOutputDecoratedRead N M))
variable (keep:∀j:Fin q,∀i l,Finset ((actualFirstStartupHybridSignBank432 cutN U Us
  Reg (j.val+1) Vread query rawRead a).Path i l))

/-- Literal actual raw held repair and true original initial
flag group priority assignment. All original region-of-raw
query/read data remain; no later RG comparison substitute. -/
def actualFirstLiteralStartupRegion432(adBound orderBound:ℕ)(j:Fin q):
    ActualOldSelectedDuhamelRegion432 (Slot N.val) (ActualOutputDecoratedRead N M):=
  actualFirstStartupSelectedRegion432 cutN U Us Reg j Vread query rawRead a
    (keep j) (guard j) adBound orderBound

/-- Ordered selected initial regions for each original whole
final merged K. Use actual group membership from packing;
the native comparison consumer reverses once for Q_k...Q_1.
No independent owner-factor multiplication. -/
def actualFirstLiteralStartupMergedRegions432 {K:Type}
    (members:K→Finset (Fin q))(adBound orderBound:ℕ)(i:K):
    List (ActualOldSelectedDuhamelRegion432 (Slot N.val) (ActualOutputDecoratedRead N M)):=
  ((List.finRange q).filter (fun j=>j∈members i)).map
    (actualFirstLiteralStartupRegion432 A cutN HF ξF cubesF GF gf aF RF netF guardsVs z
      windowFlags group query rawRead a guard keep adBound orderBound)

end Step17Source.Occupied.Marked
