import ActualOldStartupMergedKReferenceSource432
import ActualOccupiedBareTranslatedCut432
import ActualOccupiedHeldPhysicalRepairPair432

/-! The actual original same-level startup: its repaired reference is
the actual native finite-net Vstar, not an additional compatible coarse
field. The bare Wilson sign and its complete grouped support are the
old single-grid ones, with the physical AP cut carried by siteEquiv.
No spin blocking step, no hard-two MID and no outgoing graph. Source-only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Reindex
open XuGap.ActualFiniteSU2OverlapU01
open XuGap.ActualRepairReferenceCell851
open XuGap.ActualMicroscopicRowsU01
open OriginalActualCompletePathMatrix948 OriginalActualThreeListArgumentMatrices948
open OriginalActualThreeListOpenPairPaths851 XuGap.ActualExteriorCoefficientRead851
noncomputable section
variable {N:ℕ+}{Read Cell:Type}
local instance : NeZero N.val:=⟨N.ne_zero⟩
variable [LinearOrder (SignedSlot (Slot N.val))]

/-- No centering or stride enlargement at the old zero-blocking top. -/
def actualOldStartupSlotEquiv432(cut:Paper.Lattice N):
    Slot N.val≃(SpinSite N×Fin 3) where
  toFun p:=((siteEquiv N cut p.1,p.2.1),p.2.2)
  invFun q:=((siteEquiv N cut).symm q.1.1,q.1.2,q.2)
  left_inv p:=by rcases p with ⟨x,s,c⟩; simp
  right_inv q:=by rcases q with ⟨⟨x,s⟩,c⟩; simp

/-- The actual top input raw field, fixed instruction cells and
chosen repair record supply the same Vstar as the physical startup.
No independent random reference draw is introduced here. -/
def actualOldStartupRepairedReference432
    (V:Config N.val)(frames:Site N.val→SU2)
    (cells:CellComplex (n:=N.val)(Cell:=Cell))(a:ℝ)
    (fits:Cell→Site N.val→SU2):Config N.val:=
  actualOccupiedReferenceField V frames cells a fits

def actualOldStartupProjectionBank432
    (Vstar:Config N.val)(cut:Paper.Lattice N)
    (readVs:(Paper.Lattice N×Fin 4)→List Read)(rate:ℝ):
    ActualCountableColorPath (SpinSite N) (SpinSite N) Read:=
  actualBareInitialCutColorProjectionBank cut
    (actualNativeFieldToPaper N cut Vstar) readVs 1 rate

structure ActualOldStartupCountableWick432 where
  Pplus J Pminus P Pc:ActualCountableColorPath (SpinSite N) (SpinSite N) Read

/-- Literal constant chiral and real-form banks, literal P* on Vstar,
literal 1-P*. Read closure of Vstar through the full actual repair and
selector record, and same AP seam reindex, are required physical
registration receipts. Finite kept lists retain every typed label. -/
def actualOldStartupCountableWick432
    (Vstar:Config N.val)(cut:Paper.Lattice N)
    (readVs:(Paper.Lattice N×Fin 4)→List Read)(rate:ℝ):
    ActualOldStartupCountableWick432 (N:=N)(Read:=Read):=
  let P:=actualOldStartupProjectionBank432 Vstar cut readVs rate
  ⟨actualColorPlusBlock,actualColorJBlock,actualColorMinusBlock,P,
    ActualCountableColorPath.one.add (P.scale (-1))⟩

structure ActualOldStartupKeep432 (W:ActualOldStartupCountableWick432 (N:=N)(Read:=Read)) where
  Pplus:∀i j,Finset (W.Pplus.Path i j)
  J:∀i j,Finset (W.J.Path i j)
  Pminus:∀i j,Finset (W.Pminus.Path i j)
  P:∀i j,Finset (W.P.Path i j)
  Pc:∀i j,Finset (W.Pc.Path i j)

def actualOldStartupResolveReference432(cut:Paper.Lattice N)
    (W:ActualOldStartupCountableWick432 (N:=N)(Read:=Read))
    (keep:ActualOldStartupKeep432 W):
    ActualOldStartupReferenceWick432 (N:=N)(Read:=Read):=
  let f:=actualOldStartupSlotEquiv432 cut
  ⟨actualOldResolvedColorPath432 W.Pplus keep.Pplus f f,
   actualOldResolvedColorPath432 W.J keep.J f f,
   actualOldResolvedColorPath432 W.Pminus keep.Pminus f f,
   actualOldResolvedColorPath432 W.P keep.P f f,
   actualOldResolvedColorPath432 W.Pc keep.Pc f f⟩

/-- Selected final merged K base, before the existing central collar
is multiplied. Actual raw comparison is still maintained in R.regions;
the real-form J in that CAR word belongs to the original native slots. -/
def actualOldStartupFromRepairedMergedBase432
    (V:Config N.val)(frames:Site N.val→SU2)
    (cells:CellComplex (n:=N.val)(Cell:=Cell))(a:ℝ)
    (fits:Cell→Site N.val→SU2)(cut:Paper.Lattice N)
    (readVs:(Paper.Lattice N×Fin 4)→List Read)(rate:ℝ)
    (keep:ActualOldStartupKeep432 (actualOldStartupCountableWick432
      (actualOldStartupRepairedReference432 V frames cells a fits) cut readVs rate))
    (R:ActualOldStartupMergedBaseRoles432 (N:=N)(Read:=Read)):
    OldInheritedExt432 N.val:=
  actualOldStartupMergedKBase432
    (actualOldStartupResolveReference432 cut _ keep)
    (liftSpin spinJ) R

end
end Step17Source.Occupied.Marked
