import ActualOldNativeBareCutHullLocalRecovered432
import ActualCountablePathReadAgreement432
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1500000
set_option maxRecDepth 2000
variable {n:ℕ}[NeZero n]{Read:Type}{agree:Read→Prop}
def actualOldNativeBareBlockBankRead432(A B:Op n)(rad:ℕ)(rm:Link n→List Read)(stride:ℕ)(a:ℝ)
    (h:∀x y,(∀e∈actualOldNativeBareHullRead432 rad x y,∀r∈rm e,agree r)→
      actualOldNativeBareSiteBlock432 A x y=actualOldNativeBareSiteBlock432 B x y):
    ActualCountablePathReadAgreement432
      (actualOldNativeBarePhysicalBlockBank432 A rad rm stride a)
      (actualOldNativeBarePhysicalBlockBank432 B rad rm stride a) agree where
  shape _ _:=Equiv.refl _
  sameLift _ _ _:=rfl
  sameReads _ _ _:=rfl
  sameWeight _ _ _:=rfl
  coefficient i j p hp:=by
    have hh:=h i.1 j.1 (fun e he r hr=>hp r (List.mem_flatMap.mpr ⟨e,he,hr⟩))
    funext c d
    exact congrFun (congrFun hh (i.2,c)) (j.2,d)

def actualOldNativeBareInitialCutColorProjectionRead432(cut:NativeSite n)(U V:Config n)
    (rm:Link n→List Read)(stride:ℕ)(a:ℝ)
    (h:∀e,(∀r∈rm e,agree r)→U e=V e):
    ActualCountablePathReadAgreement432
      (actualOldNativeBareInitialCutColorProjectionBank432 cut U rm stride a)
      (actualOldNativeBareInitialCutColorProjectionBank432 cut V rm stride a) agree := by
  let k:=actualOldNativeBareBlockLength432
  have hH:=actualOldNativeBareBlockBankRead432 (actualOldNativeBareCutH432 cut U)
    (actualOldNativeBareCutH432 cut V) 1 rm stride a
    (fun x y hp=>(actualOldNativeBareCutHRange432 cut).localEq U V x y
      (fun e he=>h e (hp e (actualOldNativeBareHullIncludes432 x y 1 1 (by omega) e he))))
  have hT:=actualOldNativeBareBlockBankRead432 (actualOldNativeBareCutSlack432 cut U)
    (actualOldNativeBareCutSlack432 cut V) 2 rm stride a
    (fun x y hp=>(actualOldNativeBareCutSlackRange432 cut).localEq U V x y
      (fun e he=>h e (hp e (actualOldNativeBareHullIncludes432 x y 2 2 (by omega) e he))))
  have hD:=actualOldNativeBareBlockBankRead432 (actualOldNativeBareCutCappedPower432 cut U k)
    (actualOldNativeBareCutCappedPower432 cut V k) (2*k) rm stride a
    (fun x y hp=>actualOldNativeBareCutCappedPowerBlockLocal432 cut U V k x y
      (fun e he=>h e (hp e he)))
  unfold actualOldNativeBareInitialCutColorProjectionBank432
  apply ActualCountablePathReadAgreement432.scale
  apply ActualCountablePathReadAgreement432.add (ActualCountablePathReadAgreement432.refl _)
  apply ActualCountablePathReadAgreement432.scale
  apply ActualCountablePathReadAgreement432.mul hH
  apply ActualCountablePathReadAgreement432.series
  intro j
  apply ActualCountablePathReadAgreement432.series
  intro r
  by_cases hr:r<k
  · rw [if_pos (show r<actualOldNativeBareBlockLength432 from hr),if_pos (show r<actualOldNativeBareBlockLength432 from hr)]
    exact ActualCountablePathReadAgreement432.mul
      (ActualCountablePathReadAgreement432.pow hD j)
      (ActualCountablePathReadAgreement432.pow hT r)
  · rw [if_neg (show ¬r<actualOldNativeBareBlockLength432 from hr),if_neg (show ¬r<actualOldNativeBareBlockLength432 from hr)]
    exact ActualCountablePathReadAgreement432.refl _
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeBareBlockBankRead432
#print axioms Step17Source.Occupied.Marked.actualOldNativeBareInitialCutColorProjectionRead432
