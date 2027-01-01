import ActualProtectedRecordCompleteReadCoreRebound432
import ActualFirstRootedBondLinearBoundRebound432

/-! Literal actual protected bond record instantiation of native
rooted predictor linear read price. Every pair/connector read
is a member of the existing complete all-order physical MID bank;
fixed finite path maximum and true normalized J-fold mean. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeAdditiveAxialCurl851 XuGap.ActualNativeGroupedPathPrice851
open XuGap.ActualNativeCanonicalLiftPath851
open scoped BigOperators
variable {N:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]{L J:ℕ}

/-- Maximum true pair path length on its literal finite ordered
record. No arbitrary inverse/path norm supplied. -/
def actualFirstRecordPairMax432 (D:ActualFirstProtectedBondRecord432 N (I:=I) L J):ℕ:=
  Finset.univ.sup (fun p:I×I×FrameOrder=>
    (actualOrderedLiftRoute p.2.2 (D.lift p.2.1-D.lift p.1)).length)

theorem actualFirstRecordPairLengthCap432 (D:ActualFirstProtectedBondRecord432 N (I:=I) L J)
    (x y:I)(o:FrameOrder):
    (actualOrderedLiftRoute o (D.lift y-D.lift x)).length≤actualFirstRecordPairMax432 D:=
  Finset.le_sup (f:=fun p:I×I×FrameOrder=>
    (actualOrderedLiftRoute p.2.2 (D.lift p.2.1-D.lift p.1)).length)
    (Finset.mem_univ (x,y,o))

/-- Complete actual reference MID read support includes the left
pair paths, right pair paths and all ordered connector paths.
The true normalized linear rootedBond needs only this read cap. -/
theorem actualFirstRecordRootedBondReadBound432 (hL:0<L)
    (D:ActualFirstProtectedBondRecord432 N (I:=I) L J)(A:Cochain N.val)
    (δ:ℝ)(hδ:0≤δ)
    (hread:∀e∈actualFirstProtectedCompleteMidReads432 D.rootL D.rootR D.lift L J D.axis,
      |A e|≤δ):
    |actualFirstRecordRootedBondLinear432 D A|≤
      (4*(actualFirstRecordPairMax432 D:ℝ)+L)*δ:=by
  let WL:=actualOrderedFrameTable D.rootL D.lift D.σL
  let WR:=actualOrderedFrameTable D.rootR D.lift D.σR
  have hnL:∑o,WL.weight o=1:=by norm_num [WL,actualOrderedFrameTable,Fintype.card_perm,FrameOrder]
  have hnR:∑o,WR.weight o=1:=by norm_num [WR,actualOrderedFrameTable,Fintype.card_perm,FrameOrder]
  have hpL:∀o,0≤WL.weight o:=by intro o; norm_num [WL,actualOrderedFrameTable]
  have hpR:∀o,0≤WR.weight o:=by intro o; norm_num [WR,actualOrderedFrameTable]
  have hlenL:∀x y o,(WL.pair x y o).length≤actualFirstRecordPairMax432 D:=
    actualFirstRecordPairLengthCap432 D
  have hlenR:∀x y o,(WR.pair x y o).length≤actualFirstRecordPairMax432 D:=
    actualFirstRecordPairLengthCap432 D
  have hreadL:∀x y o,∀e∈actualRouteReads (WL.site x) (WL.pair x y o),|A e|≤δ:=by
    intro x y o e he
    exact hread e (Finset.mem_union_left _ (Finset.mem_union_left _
      (actualAllOrderPairLinkMem D.rootL D.lift x y o e he)))
  have hreadR:∀x y o,∀e∈actualRouteReads (WR.site x) (WR.pair x y o),|A e|≤δ:=by
    intro x y o e he
    exact hread e (Finset.mem_union_left _ (Finset.mem_union_right _
      (actualAllOrderPairLinkMem D.rootR D.lift x y o e he)))
  have hreadC:∀d:ActualFirstVariableOffsetChoice L J,
      ∀e∈actualRouteReads (WL.site (D.member d)) (List.replicate L (.inl D.axis)),|A e|≤δ:=by
    intro d e he
    apply hread e
    apply Finset.mem_union_right _
    apply Finset.mem_biUnion.mpr
    refine ⟨d,Finset.mem_univ _,List.mem_toFinset.mpr ?_⟩
    change e∈actualRouteReads (endSigned D.rootL
      (canonicalRoute (D.lift (D.member d)))) (List.replicate L (.inl D.axis)) at he
    rw [D.memberLift] at he
    exact he
  have hb:=actualRootedBondReadBound432 WL.site WR.site WL.pair WR.pair WL.weight WR.weight
    hpL hpR hnL hnR
    D.r0 D.r0 D.member D.member (fun _=>List.replicate L (.inl D.axis))
    (fun _=>(1:ℝ)/(L:ℝ)^(4*J)) (fun _=>by positivity)
    (actualFirstRecordOffsetWeight432 (J:=J) hL) A
    (actualFirstRecordPairMax432 D) (actualFirstRecordPairMax432 D) L δ hδ
    hlenL hlenR (by intro d; simp) hreadL hreadR hreadC
  change |actualFirstRecordRootedBondLinear432 D A|≤_ at hb
  calc
    _≤_:=hb
    _=_:=by ring

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualFirstRecordRootedBondReadBound432
