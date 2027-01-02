import ActualOldNativeBareCutWilsonRange432
import Mathlib.Data.ZMod.ValMinAbs
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualNativeFaceSelectorBall851
open scoped Matrix BigOperators
noncomputable section
set_option quotPrecheck false
variable {n:ℕ}[NeZero n]
theorem actualOldNativeBareDistanceLeBlockDist432(x y:XuGap.ActualFiniteSU2OverlapU01.Site n):
    actualOldNativeBareDistance432 x y≤actualOldNativeBareBlockDist432 x y:=by
  unfold actualOldNativeBareDistance432 actualOldNativeBareBlockDist432
  obtain ⟨r,hr,hR⟩:=nativeSupSpec (toNativeSite x) (toNativeSite y)
  apply Finset.sup_le
  intro i _
  have hi:=congrFun hr i
  simp only [torusShift] at hi
  let a:=toNativeSite x i-toNativeSite y i
  have he:((a.valMinAbs:ℤ):ZMod n)=((-(r i):ℤ):ZMod n):=by
    rw [ZMod.coe_valMinAbs,Int.cast_neg]
    dsimp [a]
    rw [←hi]
    abel
  have h:=ZMod.natAbs_min_of_le_div_two n a.valMinAbs (-(r i)) he (ZMod.natAbs_valMinAbs_le a)
  have hh:(r i).natAbs≤nativeSupDist (toNativeSite x) (toNativeSite y):=by
    have hhR:=hR i
    rw [Int.abs_eq_natAbs] at hhR
    exact_mod_cast hhR
  have h':a.valMinAbs.natAbs≤(r i).natAbs:=by simpa only [Int.natAbs_neg] using h
  exact h'.trans hh

theorem actualOldNativeBareHullIncludes432(x y:XuGap.ActualFiniteSU2OverlapU01.Site n)(rad R:ℕ)(hR:R≤rad+2)(e:Link n)
    (he:actualOldNativeBareBlockDist432 x e.1≤R):
    e∈actualOldNativeBareHullRead432 rad x y:=by
  simp only [actualOldNativeBareHullRead432,Finset.mem_toList,Finset.mem_filter,Finset.mem_univ,true_and]
  exact Or.inl ((actualOldNativeBareDistanceLeBlockDist432 x e.1).trans (he.trans hR))

theorem actualOldNativeBareCutCappedPowerBlockLocal432(cut:NativeSite n)(U V:Config n)
    (k:ℕ)(x y:XuGap.ActualFiniteSU2OverlapU01.Site n)(hUV:∀e∈actualOldNativeBareHullRead432 (2*k) x y,U e=V e):
    actualOldNativeBareSiteBlock432 (actualOldNativeBareCutCappedPower432 cut U k) x y=
      actualOldNativeBareSiteBlock432 (actualOldNativeBareCutCappedPower432 cut V k) x y:=by
  have hh:=((actualOldNativeBareCutSlackRange432 cut).pow k).localEq U V x y
    (fun e he=>hUV e (actualOldNativeBareHullIncludes432 x y (2*k) (k*2) (by omega) e he))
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
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeBareCutCappedPowerBlockLocal432
