import ActualNativePhysicalBareBlockReach432
import ActualOldNativeBareCappedEntryPrice432
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
open scoped Matrix BigOperators
noncomputable section
set_option quotPrecheck false
variable {n m:ℕ}[NeZero n][NeZero m]{Read:Type}
theorem actualNativePhysicalBareCappedRange432(cut:NativeSite n)(k:ℕ):
    ActualOldNativeBareBlockRange432 (fun U=>actualOldNativeBareCutCappedPower432 cut U k) (2*k) where
  localEq U V x y hUV:=by
    have hh:=((actualOldNativeBareCutSlackRange432 cut).pow k).localEq U V x y
      (fun e he=>hUV e (by omega))
    have hHS:actualOldNativeBareSiteBlockHSsq432 ((actualOldNativeBareCutSlack432 cut U)^k) x y=
        actualOldNativeBareSiteBlockHSsq432 ((actualOldNativeBareCutSlack432 cut V)^k) x y:=by
      unfold actualOldNativeBareSiteBlockHSsq432
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      exact congrArg (fun z:ℂ=>‖z‖^2) (congrFun (congrFun hh i) j)
    unfold actualOldNativeBareSiteBlock432 actualOldNativeBareCutCappedPower432 actualOldNativeBareCappedBlocks432
    simp only [hHS]
    funext i j
    rw [show ((actualOldNativeBareCutSlack432 cut U)^k) (x,i.1,i.2) (y,j.1,j.2)=
      ((actualOldNativeBareCutSlack432 cut V)^k) (x,i.1,i.2) (y,j.1,j.2) from congrFun (congrFun hh i) j]
  zero U x y h:=by
    funext i j
    exact actualOldNativeBareCappedPowerOutside432 cut U k x y h i j
def actualNativePhysicalBareProjectionReach432(cut:NativeSite n)(V:Config n)(rm:Link n→List Read)(a:ℝ)
    (L:ℕ)(hL:0<L)(hn:n=L*m)(s:Read→NativeSite m)
    (hs:∀e r,r∈rm e→s r=nativeCenteredParent (m:=m) L e.1):
    ActualNativePhysicalPathReach432 (actualOldNativeBareInitialCutColorProjectionBank432 cut V rm 1 a)
      (fun i=>nativeCenteredParent (m:=m) L i.1) (fun j=>nativeCenteredParent (m:=m) L j.1) s a :=by
  let k:=actualOldNativeBareBlockLength432
  let f:=fun i:ActualOldNativeSpinSite432 n=>nativeCenteredParent (m:=m) L i.1
  let H:=actualNativePhysicalBareBlockReach432 (actualOldNativeBareCutH432 cut) V 1 (actualOldNativeBareCutHRange432 cut) rm a L hL hn s hs
  let T:=actualNativePhysicalBareBlockReach432 (actualOldNativeBareCutSlack432 cut) V 2 (actualOldNativeBareCutSlackRange432 cut) rm a L hL hn s hs
  let D:=actualNativePhysicalBareBlockReach432 (actualOldNativeBareCutCappedPower432 cut · k) V (2*k) (actualNativePhysicalBareCappedRange432 cut k) rm a L hL hn s hs
  have hz:ActualNativePhysicalPathReach432 (ActualCountableColorPath.zero:ActualCountableColorPath (ActualOldNativeSpinSite432 n) (ActualOldNativeSpinSite432 n) Read) f f s a :=
    ⟨fun i j p=>p.elim,fun i j p=>p.elim,fun i j p=>p.elim,fun i j p=>p.elim,fun i j p=>p.elim⟩
  let powers:∀j,ActualNativePhysicalPathReach432 (ActualCountableColorPath.series
      (fun r=>(signCoeff (j*k+r):ℂ)) (fun r=>if r<k then ActualCountableColorPath.mul
      (ActualCountableColorPath.pow (actualOldNativeBarePhysicalBlockBank432 (actualOldNativeBareCutCappedPower432 cut V k) (2*k) rm 1 a) j)
      (ActualCountableColorPath.pow (actualOldNativeBarePhysicalBlockBank432 (actualOldNativeBareCutSlack432 cut V) 2 rm 1 a) r)
      else ActualCountableColorPath.zero)) f f s a :=
    fun j=>ActualNativePhysicalPathReach432.series (fun r=>(signCoeff (j*k+r):ℂ)) (fun r=>by
      by_cases hr:r<k
      · rw [if_pos hr]
        exact (D.pow j).mul (T.pow r)
      · rw [if_neg hr]
        exact hz)
  exact ((ActualNativePhysicalPathReach432.one f s a).add
    ((H.mul (ActualNativePhysicalPathReach432.series (fun _=>1) powers)).scale (1/16))).scale (1/2)
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualNativePhysicalBareProjectionReach432
