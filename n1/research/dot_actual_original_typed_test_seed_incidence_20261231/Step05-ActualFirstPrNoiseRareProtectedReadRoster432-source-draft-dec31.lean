import Step05ActualFirstPrRareFineReadRoster432
import ActualFirstProtectedPredictorReadAgreement432
import ActualFirstNativeMidReadRoster432
import Step05ActualFirstOriginalPredictorRegisteredLabels432
import Mathlib.Tactic

/-! Actual first primary noise predictor rare read registration:
complete existing two-patch ALL-order frame tests and repeated
J-fold connector numeric read bank; hard2 map each literal MID
stored link to its two true raw fine reads. Complete additional
original plateau/fallback/proof-fill/negative guard lists retained.
No independently fitted predictor or synthetic read graph. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCanonicalLiftPath851
variable (N M:ℕ+)
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero (N*2).val:=⟨(N*2).ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]
variable (cutFine:Paper.Lattice (N*2))(cutMid:Paper.Lattice N)
variable (rootL rootR:Site N.val)(lift:I→LiftVector)(L J:ℕ)(axis:Fin 4)

def actualFirstPrNoiseMidReadSet432:Finset (Link N.val):=
  actualFirstProtectedCompleteMidReads432 rootL rootR lift L J axis

/-- Exact original complete numerical MID list -> raw 2N physical
stored link pairs. Original order/list supplied, with complete
membership of the actual protected decoder. Additional full
original proof-fill/selector tests added separately as true fine
read labels. -/
def actualFirstPrNoiseFineReadList432
    (midRead:List (Link N.val))(extraFine:List (Link (N*2).val)):
    List (Link (N*2).val):=
  (midRead.flatMap fun e=>
    let p:=actualNativeMidHalfRead432 N cutFine cutMid e
    [p.1,p.2])++extraFine

theorem actualFirstPrNoiseFineHardRead_mem432
    (midRead:List (Link N.val))(extraFine:List (Link (N*2).val))
    (hComplete:midRead.toFinset=actualFirstPrNoiseMidReadSet432 N rootL rootR lift L J axis)
    (e:Link N.val)
    (he:e∈actualFirstPrNoiseMidReadSet432 N rootL rootR lift L J axis):
    let p:=actualNativeMidHalfRead432 N cutFine cutMid e
    p.1∈actualFirstPrNoiseFineReadList432 N cutFine cutMid midRead extraFine ∧
      p.2∈actualFirstPrNoiseFineReadList432 N cutFine cutMid midRead extraFine:=by
  have hm:e∈midRead:=by rw [←List.mem_toFinset,hComplete];exact he
  dsimp
  constructor <;> apply List.mem_append_left
  · apply List.mem_flatMap.mpr
    exact ⟨e,hm,by simp⟩
  · apply List.mem_flatMap.mpr
    exact ⟨e,hm,by simp⟩

def actualFirstPrNoiseRareList432 (regular:Finset (Link (N*2).val))
    (midRead:List (Link N.val))(extraFine:List (Link (N*2).val)):
    List (Link (N*2).val):=
  actualFirstPrRegularReadList432 N regular
    (actualFirstPrNoiseFineReadList432 N cutFine cutMid midRead extraFine)

theorem actualFirstPrNoiseRareExtra_mem432
    (regular:Finset (Link (N*2).val))
    (midRead:List (Link N.val))(extraFine:List (Link (N*2).val))
    (e:Link (N*2).val)(he:e∈extraFine)(hr:e∈regular):
    e∈actualFirstPrNoiseRareList432 N cutFine cutMid regular midRead extraFine:=by
  unfold actualFirstPrNoiseRareList432 actualFirstPrRegularReadList432
    actualFirstPrNoiseFineReadList432
  exact List.mem_filter.mpr ⟨List.mem_append_right _ he,by simpa using hr⟩

section Extra
open XuGap.ActualPhysicalRowPriceBinding851
variable {F B C K:Type*}[Fintype F][Fintype B][Fintype C][Fintype K]
  [DecidableEq F][DecidableEq B][DecidableEq C]
variable (X:Input (n:=(N*2).val)(m:=M.val)(F:=F)(B:=B)(C:=C)(K:=K))

/-- The extra physical proof-fill face reads use the same original
actual registered F labels and literal four stored reads (including
all four hard tiles in the prior exact rectangle source). The
remaining extra original negative/priority/guard numeric reads
are never silently dropped. -/
def actualFirstPrNoiseExtraFineReadList432 (orderedFaces:List F)
    (extraNumeric:List (Link (N*2).val)):List (Link (N*2).val):=
  orderedFaces.flatMap (actualFirstPrFineStoredReadList432 N M X)++extraNumeric

theorem actualFirstPrNoiseExtraProofFaceRead_mem432 (V:Finset PredictorLift432)
    (orderedFaces:List F)(extraNumeric:List (Link (N*2).val))
    (hComplete:orderedFaces.toFinset=actualOriginalPredictorFineRectangleCutTests432
      N X cutMid cutFine V)
    (p:F)(hp:p∈actualOriginalPredictorFineRectangleCutTests432 N X cutMid cutFine V)
    (e:Link (N*2).val)(he:e∈actualFirstPrFineStoredReadList432 N M X p):
    e∈actualFirstPrNoiseExtraFineReadList432 N M X orderedFaces extraNumeric:=by
  have hm:p∈orderedFaces:=by rw [←List.mem_toFinset,hComplete];exact hp
  unfold actualFirstPrNoiseExtraFineReadList432
  exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨p,hm,he⟩)
end Extra

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualFirstPrNoiseFineHardRead_mem432
