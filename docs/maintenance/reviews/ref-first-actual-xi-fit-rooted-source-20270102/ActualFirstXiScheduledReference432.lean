import Step05ActualOriginalReferenceFromXi432
import Step05ActualFirstGeneratedReferenceRead432
import ActualFirstRawPhysicalOuterRead432

/-! Actual first physical local reference fit, directly from
the existing original Xi periodic CellComplex and ordered net.
No independent fitted endpoint functions. Source candidate. -/
noncomputable section
namespace Step17Source.Occupied.Marked.OlderReferenceFirst
open Step17Source.Occupied.Marked
open XuGap.ActualRepairRectCuts432 XuGap.ActualRepairInstructionOrbit851
  XuGap.ActualNativeFaceSelectorBall851 XuGap.ActualRepairReferenceCell851
  XuGap.ActualRepairReferenceSchedule851 XuGap.ActualRepairReferenceGenerated851
  XuGap.ActualRepairedGaugeFrame851 XuGap.ActualFiniteSU2OverlapU01
  XuGap.ActualRepairedRouteReadSupport851
variable {n:ℕ}[NeZero n]
local instance : Fintype PhysicalSignedTagGroup:=Fintype.ofFinite _
local instance : NeZero (384*n):=⟨by have hn:=NeZero.ne n;omega⟩
variable (H C0:ℕ)(hH:0<H)(h0:0<C0)
variable (hn:2*(384*(1000*H))<n)
variable (hRoom:2*C0*(16*4001^4+1)≤H)
variable (ξ:DisplacementFields (n:=n) (384*(1000*H))×ScaledMarks n PhysicalSignedTagGroup)
variable (hξ:0<instructionLaw (384*(1000*H)) ξ)
local notation "Orig" => actualOriginalCubes432 H C0 hH h0 hRoom ξ hξ
local notation "Cell" => ActualPeriodicCell432 (1000*H) ξ Orig
local notation "Cpx" => actualOriginalXiCellComplex432 H C0 hH h0 (by omega) hRoom ξ hξ
local notation "Rank" => actualPeriodicDimensionRank432 (1000*H) ξ Orig
local notation "Net" => actualOriginalPhysicalOrderedCellNet432 (1000*H) ξ Orig

def actualFirstXiFit432(U:Config n)(G:XuGap.ActualFiniteSU2OverlapU01.Site n→SU2)
    (a:ℝ)(R:ℕ→ℝ)(s:Finset SU2):Frames n Cell:=
  actualFirstGeneratedReferenceFit432 Cpx U G a R Rank (Net s) 5

def actualFirstXiReference432(U:Config n)(G:XuGap.ActualFiniteSU2OverlapU01.Site n→SU2)
    (a:ℝ)(R:ℕ→ℝ)(s:Finset SU2):Config n:=
  actualOccupiedReferenceField U G Cpx a
    (actualFirstXiFit432 H C0 hH h0 hn hRoom ξ hξ U G a R s)

/-- The literal old repair donor acts on G-frame raw field then
undoes G; no independent retained chart or fitted endpoint. -/
theorem actualFirstXiReferenceExact432
    (U:Config n)(G:XuGap.ActualFiniteSU2OverlapU01.Site n→SU2)
    (a:ℝ)(R:ℕ→ℝ)(s:Finset SU2):
    actualFirstXiReference432 H C0 hH h0 hn hRoom ξ hξ U G a R s=
      gaugeFrame (fun x=>(G x)⁻¹)
        (actualOriginalXiReference432 H C0 hH h0 (by omega) hRoom ξ hξ
          (gaugeFrame G U) a R s):=by
  rfl

/-- Every selected fit value is produced from the same original
geometry, actual first-passing ordered finite net, no new fit. -/
theorem actualFirstXiReferenceLocal432
    (U V:Config n)(G G':XuGap.ActualFiniteSU2OverlapU01.Site n→SU2)
    (a:ℝ)(R:ℕ→ℝ)(s:Finset SU2)(e:Link n)
    (hU:∀l∈Cpx.closure (Cpx.owns e),U l=V l)
    (hG:∀x∈frameReads (Cpx.closure (Cpx.owns e)),G x=G' x):
    actualFirstXiReference432 H C0 hH h0 hn hRoom ξ hξ U G a R s e=
      actualFirstXiReference432 H C0 hH h0 hn hRoom ξ hξ V G' a R s e:=by
  exact actualFirstGeneratedReferenceLocal432 Cpx U V G G' a R Rank (Net s) 5 e hU hG

end Step17Source.Occupied.Marked.OlderReferenceFirst

namespace Step17Source.Occupied.HardTwo
open XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualRepairInstructionOrbit851
  XuGap.ActualNativeFaceSelectorBall851
variable {n:ℕ}[NeZero n]
local instance : Fintype PhysicalSignedTagGroup:=Fintype.ofFinite _
/-- Exact full potential original instruction records retained
at each actual selected repaired physical link. Radius includes
the actual color recursion and finite local rectangular descents.
The complete original c+2 halo is subsequently projected. -/
def actualFirstXiDeterminationRadius432(H:ℕ):ℕ:=
  actualRadiusCompleteRecordWindow432 H +100*H+2
def actualFirstXiRecordCenters432(H:ℕ)
    (E:Finset (XuGap.ActualFiniteSU2OverlapU01.Link n)):Finset Index:=by
  classical
  exact (Finset.univ.filter (fun x:NativeSite n=>∃e∈E,
    nativeSupDist (toNativeSite e.1) x≤actualFirstXiDeterminationRadius432 H)).image
      actualSiteLift432

theorem actualFirstXiRecordCenterNative432(H:ℕ)
    (E:Finset (XuGap.ActualFiniteSU2OverlapU01.Link n))
    (e:XuGap.ActualFiniteSU2OverlapU01.Link n)(he:e∈E)
    (x:NativeSite n)(hx:nativeSupDist (toNativeSite e.1) x≤actualFirstXiDeterminationRadius432 H):
    x∈actualRecordCentresNative (n:=n)
      (fun (_:Unit)=>actualFirstXiRecordCenters432 H E) ():=by
  classical
  apply Finset.mem_image.mpr
  refine ⟨actualSiteLift432 x,Finset.mem_image.mpr ⟨x,Finset.mem_filter.mpr
    ⟨Finset.mem_univ _,e,he,hx⟩,rfl⟩,?_⟩
  exact actualSiteLiftProjection432 x

end Step17Source.Occupied.HardTwo
