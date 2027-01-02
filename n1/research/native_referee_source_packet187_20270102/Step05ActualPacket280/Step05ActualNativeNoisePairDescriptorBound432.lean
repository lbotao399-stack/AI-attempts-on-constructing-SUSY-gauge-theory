import Step05ActualNativeActualNoisePairLiftRead432
import Step05ActualNativeLiftedCoordinateListBound432
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCanonicalLiftPath851
open XuGap.ActualNativeSignedRootedPredictor851
open scoped BigOperators
variable {I:Type}[Fintype I]
theorem rawTopNativeNoisePairDescriptorBound432(step:ActualOrdinaryHistoryStep)
    (lift:I→LiftVector)(x:LiftVector)(j:Fin 4){k:ℕ}(q:Fin k→RawTopNativeLiftedJetSlot432):
    ∃P:ℕ,(∀t a,|(q t).1.1 a|≤(P:ℤ))∧
      (∀e:Bool,∀i l:I,∀o:FrameOrder,∀d∈rawTopNativeLiftedPathDescriptors432
         (rawTopNativeNoiseLiftStart432 step (if e then rawTopNativeLiftedStepEnd432 x (.inl j) else x) (lift i))
         (actualOrderedLiftRoute o (lift l-lift i)),∀a,|d.1.1 a|≤(P:ℤ))∧
      (∀i:I,∀d∈rawTopNativeLiftedPathDescriptors432 (rawTopNativeNoiseLiftStart432 step x (lift i))
         (List.replicate step.L (.inl j)),∀a,|d.1.1 a|≤(P:ℤ)):=by
  classical
  let ds:=fun a:Bool×I×I×FrameOrder=>rawTopNativeLiftedPathDescriptors432
        (rawTopNativeNoiseLiftStart432 step (if a.1 then rawTopNativeLiftedStepEnd432 x (.inl j) else x) (lift a.2.1))
        (actualOrderedLiftRoute a.2.2.2 (lift a.2.2.1-lift a.2.1))
  let ls:=fun i:I=>rawTopNativeLiftedPathDescriptors432 (rawTopNativeNoiseLiftStart432 step x (lift i))
        (List.replicate step.L (.inl j))
  have hD(a:Bool×I×I×FrameOrder):=rawTopNativeLiftedCoordinateListBound432 ((ds a).map (fun d=>d.1.1))
  have hL(i:I):=rawTopNativeLiftedCoordinateListBound432 ((ls i).map (fun d=>d.1.1))
  choose P hP using hD
  choose Q hQ using hL
  obtain ⟨R,hR⟩:=rawTopNativeLiftedCoordinateListBound432 ((List.ofFn q).map (fun d=>d.1.1))
  let B:=R+∑a:Bool×I×I×FrameOrder,P a+∑i:I,Q i
  refine ⟨B,?_,?_,?_⟩
  · intro t a
    have hm:(q t).1.1∈(List.ofFn q).map (fun d=>d.1.1):=List.mem_map.mpr ⟨q t,List.mem_ofFn.mpr ⟨t,rfl⟩,rfl⟩
    exact (hR _ hm a).trans (by unfold B;exact_mod_cast (show R≤R+∑a:Bool×I×I×FrameOrder,P a+∑i:I,Q i by omega))
  · intro e i l o d hd a
    let b:Bool×I×I×FrameOrder:=(e,i,l,o)
    have hm:d.1.1∈(ds b).map (fun d=>d.1.1):=List.mem_map.mpr ⟨d,hd,rfl⟩
    have h:=Finset.single_le_sum (f:=P) (fun _ _=>Nat.zero_le _) (Finset.mem_univ b)
    exact (hP b _ hm a).trans (by unfold B;exact_mod_cast (show P b≤R+∑a:Bool×I×I×FrameOrder,P a+∑i:I,Q i by omega))
  · intro i d hd a
    have hm:d.1.1∈(ls i).map (fun d=>d.1.1):=List.mem_map.mpr ⟨d,hd,rfl⟩
    have h:=Finset.single_le_sum (f:=Q) (fun _ _=>Nat.zero_le _) (Finset.mem_univ i)
    exact (hQ i _ hm a).trans (by unfold B;exact_mod_cast (show Q i≤R+∑a:Bool×I×I×FrameOrder,P a+∑i:I,Q i by omega))
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeNoisePairDescriptorBound432
