import ActualOldNativeLocalPrimitiveChart432
import ActualOldNativeFirstW1CommonPureGaugeCap432
import ActualOldNativeFirstW1SmoothPurePointPrice432
import ActualOldNativeFirstRawProductGaugeShape432
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo XuGap.ActualFiniteSU2OverlapU01
  XuGap.ActualReplicaPlaquette851 XuGap.ActualReplicaParent851
  XuGap.ActualRepairCompatiblePair851 XuGap.ActualRepairedGaugeFrame851
  XuGap.ActualNativeCurvatureChord851
open scoped BigOperators Matrix
noncomputable section
set_option quotPrecheck false
variable {n m:ℕ}[NeZero n][NeZero m]
theorem actualOldNativeUndoGaugeChordEq432(f:Site n→SU2)(V:Config n)(e:Link n):
    chord (gaugeFrame (fun x=>(f x)⁻¹) V e)=chord (V e*(gaugeFrame f (fun _=>1) e)⁻¹):=by
  let A:=gaugeFrame (fun x=>(f x)⁻¹) V
  have h:gaugeFrame f A=V:=by
    dsimp [A]
    rw [actualOldNativeCommonGaugeCompose432]
    funext l
    simp [gaugeFrame]
  rw [←h,actualOldNativeCommonGaugeRelativeChord432]
  rw [h]
  simp [A]
namespace ActualOldNativeAlignedScheduledRepair432
variable {FineCell CoarseCell:Type}(R:ActualOldNativeAlignedScheduledRepair432 n m FineCell CoarseCell)
theorem actualOldNativeLocalGaugedPairReadChord432(U:Config n)(g:Site m→SU2)(δ:ℝ)
    (hδ:0≤δ)(hd:0≤R.d0)(hχ:∀s,0≤R.χ s∧R.χ s≤1)
    (S:Finset (ActualOldNativeLocalPrimitiveRead432 n m))
    (hX:∀e:Link n,Sum.inl e∈S→crosses R.L e.1 e.2→
      chord (gaugeFrame (fun x=>(g x)⁻¹) (R.pair U).Ustar (physicalParent (m:=m) R.L e.1,e.2))≤δ)
    (hF:∀e:Link n,Sum.inr (Sum.inl e)∈S→crosses R.L e.1 e.2→
      chord (gaugeFrame (fun x=>(g x)⁻¹) (R.pair U).Ustar (physicalParent (m:=m) R.L e.1,e.2))≤δ)
    (hC:∀e:Link m,Sum.inr (Sum.inr e)∈S→
      chord (gaugeFrame (fun x=>(g x)⁻¹) (R.pair U).Ustar e)≤δ):
    let f:=fun x=>(R.pureRawFrame432 U g x)⁻¹
    let k:=fun y=>(g y)⁻¹
    let p:=actualOldNativeJointGaugeHeldPair432 (R.pair U) f k
    (∀y,f (fineCenter R.L R.hL R.hNM y)=k y)∧
    (∀e∈S,actualOldNativeLocalPrimitiveChord432 p e≤2*R.d0+δ):=by
  refine ⟨?_,?_⟩
  · intro y
    exact congrArg Inv.inv (R.pureRawFrameCenter432 U g y)
  · intro e he
    rcases e with x|x
    · change chord (gaugeFrame (fun x=>(R.pureRawFrame432 U g x)⁻¹) (R.pair U).Vcolumn x)≤_
      rw [actualOldNativeUndoGaugeChordEq432]
      exact R.rawColumnPureReadCap432 U g δ hδ hd hχ x (hX x he)
    · rcases x with x|x
      · change chord (gaugeFrame (fun x=>(R.pureRawFrame432 U g x)⁻¹) (R.pair U).Vf x)≤_
        rw [actualOldNativeUndoGaugeChordEq432]
        exact R.alignedFinePureReadCap432 U g δ hδ hd hχ x (hF x he)
      · change chord (gaugeFrame (fun x=>(g x)⁻¹) (R.pair U).Ustar x)≤_
        exact (hC x he).trans (by linarith)
end ActualOldNativeAlignedScheduledRepair432
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.ActualOldNativeAlignedScheduledRepair432.actualOldNativeLocalGaugedPairReadChord432

