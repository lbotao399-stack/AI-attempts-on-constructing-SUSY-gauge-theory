import ActualOldNativeFlatColorLift432
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
open scoped BigOperators Matrix
noncomputable section
set_option quotPrecheck false
variable {n:ℕ}[NeZero n]
local notation "Spin" => ActualOldNativeSpinSite432 n
local notation "SpinOp" => ActualOldNativeFlatSpinOp432 n

theorem actualOldNativeFlatColorLiftNeg432(A:SpinOp):
    actualOldNativeFlatColorLift432 (-A)=-actualOldNativeFlatColorLift432 A:=by
  simpa only [neg_one_smul] using actualOldNativeFlatColorLiftScale432 (-1) A
theorem actualOldNativeFlatColorLiftSub432(A B:SpinOp):
    actualOldNativeFlatColorLift432 (A-B)=actualOldNativeFlatColorLift432 A-actualOldNativeFlatColorLift432 B:=by
  rw [sub_eq_add_neg,actualOldNativeFlatColorLiftAdd432,actualOldNativeFlatColorLiftNeg432,←sub_eq_add_neg]
theorem actualOldNativeFlatColorLiftSum432{J:Type}[DecidableEq J](s:Finset J)(A:J→SpinOp):
    actualOldNativeFlatColorLift432 (∑i∈s,A i)=∑i∈s,actualOldNativeFlatColorLift432 (A i):=by
  induction s using Finset.induction_on with
  | empty=>ext i j;simp [actualOldNativeFlatColorLift432]
  | @insert i s hi ih=>rw [Finset.sum_insert hi,actualOldNativeFlatColorLiftAdd432,ih,Finset.sum_insert hi]

def actualOldNativeFlatSpinShift432(cut:NativeSite n)(μ:Fin 4):SpinOp:=
  fun i j=>if j.1=advance i.1 μ∧i.2=j.2 then
    if toNativeSite i.1 μ=cut μ then -1 else 1 else 0
def actualOldNativeFlatSpinLift432(T:Matrix (Fin 4) (Fin 4) ℂ):SpinOp:=
  fun i j=>if i.1=j.1 then T i.2 j.2 else 0

def actualOldNativeBareFlatH432(cut:NativeSite n):SpinOp:=
  actualOldNativeFlatSpinLift432 gradingSpin*(-1+∑μ:Fin 4,
    ((1-(1/2:ℂ) • (actualOldNativeFlatSpinShift432 cut μ+
      star (actualOldNativeFlatSpinShift432 cut μ)))+
      actualOldNativeFlatSpinLift432 (gammaSpin μ)*((1/2:ℂ) •
        (actualOldNativeFlatSpinShift432 cut μ-star (actualOldNativeFlatSpinShift432 cut μ)))))
def actualOldNativeBareFlatT432(cut:NativeSite n):SpinOp:=
  1-(1/256:ℂ) • (actualOldNativeBareFlatH432 cut)^2

theorem actualOldNativeBareFlatHColor432(cut:NativeSite n):
    actualOldNativeBareCutH432 cut (fun _=>1)=actualOldNativeFlatColorLift432 (actualOldNativeBareFlatH432 cut):=by
  unfold actualOldNativeBareFlatH432
  simp only [actualOldNativeFlatColorLiftMul432,actualOldNativeFlatColorLiftAdd432,actualOldNativeFlatColorLiftSub432,
    actualOldNativeFlatColorLiftNeg432,actualOldNativeFlatColorLiftScale432,actualOldNativeFlatColorLiftStar432,
    actualOldNativeFlatColorLiftSum432,actualOldNativeFlatColorLiftOne432]
  unfold actualOldNativeFlatSpinShift432 actualOldNativeFlatSpinLift432
  simp only [←actualOldNativeBareFlatShiftColor432,←actualOldNativeBareLiftSpinColor432]
  rfl

theorem actualOldNativeBareFlatTColor432(cut:NativeSite n):
    actualOldNativeBareCutSlack432 cut (fun _=>1)=actualOldNativeFlatColorLift432 (actualOldNativeBareFlatT432 cut):=by
  unfold actualOldNativeBareCutSlack432 slack actualOldNativeBareFlatT432
  rw [actualOldNativeFlatColorLiftSub432,actualOldNativeFlatColorLiftOne432,actualOldNativeFlatColorLiftScale432,
    actualOldNativeFlatColorLiftPow432,←actualOldNativeBareFlatHColor432]

def actualOldNativeBareFlatCappedSpin432(cut:NativeSite n)(k:ℕ):SpinOp:=
  fun i j=>(actualOldNativeBareBlockProfile432
    (actualOldNativeBareSiteBlockHSsq432 (actualOldNativeFlatColorLift432 ((actualOldNativeBareFlatT432 cut)^k)) i.1 j.1/
      actualOldNativeBareBlockScale432 k):ℂ)*((actualOldNativeBareFlatT432 cut)^k) i j

theorem actualOldNativeBareFlatCappedColor432(cut:NativeSite n)(k:ℕ):
    actualOldNativeBareCutCappedPower432 cut (fun _=>1) k=
      actualOldNativeFlatColorLift432 (actualOldNativeBareFlatCappedSpin432 cut k):=by
  unfold actualOldNativeBareCutCappedPower432
  rw [actualOldNativeBareFlatTColor432,←actualOldNativeFlatColorLiftPow432]
  ext i j
  unfold actualOldNativeBareCappedBlocks432 actualOldNativeBareFlatCappedSpin432 actualOldNativeFlatColorLift432
  by_cases h:i.2.2=j.2.2 <;> simp [h]
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeBareFlatHColor432
#print axioms Step17Source.Occupied.Marked.actualOldNativeBareFlatCappedColor432
