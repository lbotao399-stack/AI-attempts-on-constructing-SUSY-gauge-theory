import Step05ActualNativeActualX0CrossPeriodFine432
import Step05ActualNativeLiftedCoordinateListBound432
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCanonicalLiftPath851
open XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualNativeSignedPathStokes948
open XuGap.ActualOldReverseRawTaggedPredictor432 XuGap.ActualFrameCompletedProjector851
open scoped BigOperators
theorem rawTopNativeX0DescriptorBound432{I:Type}[Fintype I](L:ℕ)(y:LiftVector)(lift:I→LiftVector)
    (q:RawTopNativeLiftedJetSlot432):
    ∃P:ℕ,(∀j,|q.1.1 j|≤(P:ℤ))∧
    ∀i j:I,∀o:FrameOrder,∀d∈rawTopNativeLiftedPathDescriptors432
      (rawTopNativeLiftedPathEnd432 (fun t=>(L:ℤ)*y t) (canonicalRoute (lift i)))
        (actualOrderedLiftRoute o (lift j-lift i)),∀k,|d.1.1 k|≤(P:ℤ):=by
  classical
  let ds:=fun a:I×I×FrameOrder=>rawTopNativeLiftedPathDescriptors432
      (rawTopNativeLiftedPathEnd432 (fun t=>(L:ℤ)*y t) (canonicalRoute (lift a.1)))
        (actualOrderedLiftRoute a.2.2 (lift a.2.1-lift a.1))
  have h(a:I×I×FrameOrder):=rawTopNativeLiftedCoordinateListBound432 ((ds a).map (fun d=>d.1.1))
  choose P hP using h
  let B:=∑a:I×I×FrameOrder,P a
  obtain ⟨Q,hQ⟩:=rawTopNativeLiftedCoordinateListBound432 [q.1.1]
  refine ⟨B+Q,?_,?_⟩
  · intro j
    exact (hQ q.1.1 (by simp) j).trans (by exact_mod_cast Nat.le_add_left Q B)
  · intro i j o d hd k
    let a:I×I×FrameOrder:=(i,j,o)
    have hmem:d.1.1∈(ds a).map (fun d=>d.1.1):=List.mem_map.mpr ⟨d,hd,rfl⟩
    have hle:P a≤B:=Finset.single_le_sum (f:=P) (fun _ _=>Nat.zero_le _) (Finset.mem_univ a)
    exact (hP a d.1.1 hmem k).trans (by exact_mod_cast hle.trans (Nat.le_add_right B Q))
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeX0DescriptorBound432
