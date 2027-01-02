import ActualOldNativeBareCutHullLocal432
import ActualCountablePathReadAgreement432
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
open scoped BigOperators Matrix
noncomputable section
set_option quotPrecheck false
variable {n:ℕ}[NeZero n]{Read:Type}{agree:Read→Prop}
def actualOldNativeBareBlockReadAgreement432(A B:Op n)(rad:ℕ)(rm:Link n→List Read)(stride:ℕ)(a:ℝ)
    (h:∀x y,(∀r∈(actualOldNativeBareHullRead432 rad x y).flatMap rm,agree r)→
      actualOldNativeBareSiteBlock432 A x y=actualOldNativeBareSiteBlock432 B x y):
    ActualCountablePathReadAgreement432
      (actualOldNativeBarePhysicalBlockBank432 A rad rm stride a)
      (actualOldNativeBarePhysicalBlockBank432 B rad rm stride a) agree where
  shape _ _:=Equiv.refl _
  sameLift _ _ _:=rfl
  sameReads _ _ _:=rfl
  sameWeight _ _ _:=rfl
  coefficient i j p hp:=by
    have he:=h i.1 j.1 hp
    funext c d
    exact congrFun (congrFun he (i.2,c)) (j.2,d)

def actualOldNativeBareHReadAgreement432(cut:NativeSite n)(U V:Config n)(rm:Link n→List Read)(stride:ℕ)(a:ℝ)
    (h:∀e,(∀r∈rm e,agree r)→U e=V e):
    ActualCountablePathReadAgreement432
      (actualOldNativeBarePhysicalBlockBank432 (actualOldNativeBareCutH432 cut U) 1 rm stride a)
      (actualOldNativeBarePhysicalBlockBank432 (actualOldNativeBareCutH432 cut V) 1 rm stride a) agree:=
  actualOldNativeBareBlockReadAgreement432 _ _ 1 rm stride a (fun x y hp=>
    (actualOldNativeBareCutHRange432 cut).localEq U V x y (fun e he=>h e (fun r hr=>
      hp r (List.mem_flatMap.mpr ⟨e,actualOldNativeBareHullIncludes432 x y 1 1 (by omega) e he,hr⟩))))
def actualOldNativeBareSlackReadAgreement432(cut:NativeSite n)(U V:Config n)(rm:Link n→List Read)(stride:ℕ)(a:ℝ)
    (h:∀e,(∀r∈rm e,agree r)→U e=V e):
    ActualCountablePathReadAgreement432
      (actualOldNativeBarePhysicalBlockBank432 (actualOldNativeBareCutSlack432 cut U) 2 rm stride a)
      (actualOldNativeBarePhysicalBlockBank432 (actualOldNativeBareCutSlack432 cut V) 2 rm stride a) agree:=
  actualOldNativeBareBlockReadAgreement432 _ _ 2 rm stride a (fun x y hp=>
    (actualOldNativeBareCutSlackRange432 cut).localEq U V x y (fun e he=>h e (fun r hr=>
      hp r (List.mem_flatMap.mpr ⟨e,actualOldNativeBareHullIncludes432 x y 2 2 (by omega) e he,hr⟩))))
def actualOldNativeBarePowerReadAgreement432(cut:NativeSite n)(U V:Config n)(k:ℕ)
    (rm:Link n→List Read)(stride:ℕ)(a:ℝ)(h:∀e,(∀r∈rm e,agree r)→U e=V e):
    ActualCountablePathReadAgreement432
      (actualOldNativeBarePhysicalBlockBank432 (actualOldNativeBareCutCappedPower432 cut U k) (2*k) rm stride a)
      (actualOldNativeBarePhysicalBlockBank432 (actualOldNativeBareCutCappedPower432 cut V k) (2*k) rm stride a) agree:=
  actualOldNativeBareBlockReadAgreement432 _ _ (2*k) rm stride a (fun x y hp=>
    actualOldNativeBareCutCappedPowerBlockLocal432 cut U V k x y (fun e he=>h e (fun r hr=>
      hp r (List.mem_flatMap.mpr ⟨e,he,hr⟩))))
def actualOldNativeBareProjectionReadAgreement432(cut:NativeSite n)(U V:Config n)
    (rm:Link n→List Read)(stride:ℕ)(a:ℝ)(h:∀e,(∀r∈rm e,agree r)→U e=V e):
    ActualCountablePathReadAgreement432
      (actualOldNativeBareInitialCutColorProjectionBank432 cut U rm stride a)
      (actualOldNativeBareInitialCutColorProjectionBank432 cut V rm stride a) agree:=by
  let k:=actualOldNativeBareBlockLength432
  let hH:=actualOldNativeBareHReadAgreement432 cut U V rm stride a h
  let hT:=actualOldNativeBareSlackReadAgreement432 cut U V rm stride a h
  let hD:=actualOldNativeBarePowerReadAgreement432 cut U V k rm stride a h
  unfold actualOldNativeBareInitialCutColorProjectionBank432
  dsimp only
  apply ActualCountablePathReadAgreement432.scale
  apply ActualCountablePathReadAgreement432.add (ActualCountablePathReadAgreement432.refl _)
  apply ActualCountablePathReadAgreement432.scale
  apply ActualCountablePathReadAgreement432.mul hH
  apply ActualCountablePathReadAgreement432.series
  intro j
  apply ActualCountablePathReadAgreement432.series
  intro r
  by_cases hr:r<actualOldNativeBareBlockLength432
  · simp only [hr,if_true]
    exact (hD.pow j).mul (hT.pow r)
  · simp only [hr,if_false]
    exact ActualCountablePathReadAgreement432.refl _
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeBareProjectionReadAgreement432
