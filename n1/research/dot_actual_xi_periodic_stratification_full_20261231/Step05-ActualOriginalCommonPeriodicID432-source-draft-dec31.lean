import Step05ActualOriginalOrderedOrientedNet432

/-! Common genuine periodic ID carrier for two original ξ draws.
Retained subtypes differ, so use all geometric IDs with inactive
empty closure on nonretained IDs. No inactive ID owns any link;
induction proves exact physical schedule equality to true subtype.
This is the carrier needed by actual SameLocalRecord cross replay. -/
namespace XuGap.ActualRepairRectCuts432
open ActualNativeFaceSelectorBall851 ActualRepairInstructionOrbit851
  ActualRepairReferenceCell851 ActualRepairReferenceSchedule851
  ActualRepairReferenceGenerated851 ActualRepairLocalNet851
noncomputable section
variable {n:ℕ}[NeZero n]
local instance : Fintype PhysicalSignedTagGroup:=Fintype.ofFinite _
local instance (R:ℕ):DecidableEq (RecordDisplacement R):=Classical.decEq _
local instance : NeZero (384*n):=⟨by have hn:=NeZero.ne n;omega⟩

section
variable {H:ℕ}(r:ℕ)
variable (a:DisplacementFields (n:=n) (384*r)×ScaledMarks n PhysicalSignedTagGroup)
variable (cubes:Finset (PeriodicRect432 n H))
local notation "Cell" => ActualPeriodicCell432 r a cubes
local notation "ID" => PeriodicRect432 n H
variable (G:ActualPeriodicStratificationReceipt432 r a cubes)
local notation "C" => actualPeriodicCellComplex432 r a cubes G

def actualCommonIDClosure432 (p:ID):Finset (ActualFiniteSU2OverlapU01.Link n):=by
  classical
  exact if h:p∈actualDescendingCells432 r a 5 cubes then
    C.closure ⟨p,h⟩ else ∅

theorem actualCommonIDClosureRetained432 (c:Cell):
    actualCommonIDClosure432 r a cubes G c.val=C.closure c:=by
  classical
  unfold actualCommonIDClosure432
  rw [dif_pos c.property]

def actualCommonIDCellComplex432:CellComplex (n:=n) (Cell:=ID):=by
  classical
  refine ⟨fun e=>(C.owns e).val,actualCommonIDClosure432 r a cubes G,?_,?_,
    fun x j i=>(C.faceCell x j i).val,?_⟩
  · intro e
    rw [actualCommonIDClosureRetained432]
    exact C.ownedMem e
  · intro c e he f hf
    by_cases hc:c∈actualDescendingCells432 r a 5 cubes
    · let c0:Cell:=⟨c,hc⟩
      have hEq:actualCommonIDClosure432 r a cubes G c=C.closure c0:=
        actualCommonIDClosureRetained432 r a cubes G c0
      rw [hEq] at he ⊢
      rw [actualCommonIDClosureRetained432] at hf
      exact C.lowerClosure c0 e he hf
    · unfold actualCommonIDClosure432 at he
      rw [dif_neg hc] at he
      exact False.elim (Finset.notMem_empty _ he)
  · intro x j i hne
    rw [actualCommonIDClosureRetained432]
    exact C.faceWhole x j i hne

local notation "D" => actualCommonIDCellComplex432 r a cubes G

def actualCommonIDRank432 (c:ID):ℕ:=dim (standardRectLift432 c)

def actualCommonIDNet432 (s:Finset Gauge)(p:ID):
    List (ActualFiniteSU2OverlapU01.Site n→Gauge):=
  (actualOriginalOrientedNet432 r a p (actualPeriodicCellSites432 p) s).map
    (fun f x=>f (ActualGeneratedSeedGeometry851.toNativeSite x))

theorem actualCommonIDNetRetained432 (s:Finset Gauge)(c:Cell):
    actualCommonIDNet432 r a s c.val=actualOriginalPhysicalOrderedCellNet432 r a cubes s c:=rfl

theorem actualCommonIDPassRetained432 (U:ActualFiniteSU2OverlapU01.Config n)
    (c:Cell)(z:ℝ):passes D U c.val z↔passes C U c z:=by
  unfold passes fit
  change (∃g,∀e∈actualCommonIDClosure432 r a cubes G c.val,_)↔_
  rw [actualCommonIDClosureRetained432]

theorem actualCommonIDBoundaryRetained432 (U V:ActualFiniteSU2OverlapU01.Config n)
    (c:Cell)(z:ℝ)(g:ActualFiniteSU2OverlapU01.Site n→Gauge)
    (h:∀e∈C.closure c,U e=V e):
    boundaryFit D U c.val g z↔boundaryFit C V c g z:=by
  change (∀e∈actualCommonIDClosure432 r a cubes G c.val,(C.owns e).val≠c.val→_)↔_
  rw [actualCommonIDClosureRetained432]
  constructor
  · intro hu e he hn
    rw [←h e he]
    exact hu e he (fun h=>hn (Subtype.ext h))
  · intro hv e he hn
    rw [h e he]
    exact hv e he (fun h=>hn (congrArg Subtype.val h))

theorem actualCommonIDFirstFitRetained432 (U V:ActualFiniteSU2OverlapU01.Config n)
    (c:Cell)(z:ℝ)(l:List (ActualFiniteSU2OverlapU01.Site n→Gauge))
    (h:∀e∈C.closure c,U e=V e):
    firstFit D U c.val z l=firstFit C V c z l:=by
  classical
  induction l with
  | nil=>rfl
  | cons f l ih =>
    by_cases hFit:boundaryFit C V c f z
    · have hD:boundaryFit D U c.val f z:=
        (actualCommonIDBoundaryRetained432 r a cubes G U V c z f h).mpr hFit
      simp [firstFit,hD,hFit]
    · have hD:¬boundaryFit D U c.val f z:=fun hh=>
        hFit ((actualCommonIDBoundaryRetained432 r a cubes G U V c z f h).mp hh)
      simp [firstFit,hD,hFit,ih]

theorem actualCommonIDRepairedReferenceEqual432 (U:ActualFiniteSU2OverlapU01.Config n)(z:ℝ)
    (gD:Frames n ID)(gC:Frames n Cell)
    (h:∀c:Cell,gD c.val=gC c)(e:ActualFiniteSU2OverlapU01.Link n):
    repairedReference D U z gD e=repairedReference C U z gC e:=by
  classical
  unfold repairedReference
  change (if passes D U (C.owns e).val z then U e else
      (gD (C.owns e).val e.1)⁻¹*gD (C.owns e).val (ActualFiniteSU2OverlapU01.advance e.1 e.2))=_
  rw [actualCommonIDPassRetained432,h]

theorem actualCommonIDScheduleEqual432 (U:ActualFiniteSU2OverlapU01.Config n)(z:ℝ)
    (R:ℕ→ℝ)(s:Finset Gauge):
    ∀k(c:Cell),
      scheduleFrames D U z R (actualCommonIDRank432 (n:=n) (H:=H))
        (actualCommonIDNet432 r a s) k c.val=
      scheduleFrames C U z R (actualPeriodicDimensionRank432 r a cubes)
        (actualOriginalPhysicalOrderedCellNet432 r a cubes s) k c:=by
  classical
  intro k
  induction k with
  | zero=>intro c;rfl
  | succ k ih =>
    intro c
    simp only [scheduleFrames,updateRank,actualCommonIDRank432,actualPeriodicDimensionRank432,
      actualCommonIDNetRetained432]
    by_cases hk:dim (standardRectLift432 c.val)=k
    · rw [if_pos hk,if_pos hk]
      apply actualCommonIDFirstFitRetained432
      intro e he
      exact actualCommonIDRepairedReferenceEqual432 r a cubes G U z _ _ ih e
    · rw [if_neg hk,if_neg hk]
      exact ih c

theorem actualCommonIDGeneratedReferenceEqual432 (U:ActualFiniteSU2OverlapU01.Config n)(z:ℝ)
    (R:ℕ→ℝ)(s:Finset Gauge)(k:ℕ):
    generatedReference D U z R (actualCommonIDRank432 (n:=n) (H:=H))
      (actualCommonIDNet432 r a s) k=
    generatedReference C U z R (actualPeriodicDimensionRank432 r a cubes)
      (actualOriginalPhysicalOrderedCellNet432 r a cubes s) k:=by
  funext e
  unfold generatedReference
  exact actualCommonIDRepairedReferenceEqual432 r a cubes G U z _ _
    (actualCommonIDScheduleEqual432 r a cubes G U z R s k) e

end
#print axioms actualCommonIDScheduleEqual432
#print axioms actualCommonIDGeneratedReferenceEqual432
end
end XuGap.ActualRepairRectCuts432
