import ActualPaperNativeBasedPairDescriptorRetained432
import Step05ActualNativeCopiedFineMarkBasedBank432

/-! True before-L and before-period physical based bank derivatives
under the original nonwrapping stage with P=(J+3)L. Actual retained
occurrences populated from the exact physical pair read, not supplied
as an independent bound. Both external copied and independent scalar
fine marked field are the same original physical two-stage insertion.
-/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualFrameCompletedProjector851
open XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualNativeCanonicalLiftPath851
open XuGap.ActualReplicaParent851 XuGap.ActualReplicaPlaquette851
open scoped ContDiff Topology

theorem actualPaperNativeCopiedBasedBankUniform432(K J:ℕ):
    ∃D:ℝ,1≤D∧∀(I:Type)[Fintype I][Nonempty I][DecidableEq I],∀(n m:ℕ)[NeZero n][NeZero m],
    ∀(L:ℕ)(hL:0<L)(hn:n=L*m)(V:Config m)(e:Link n)(b:ActualFrameInput n),
    ‖b‖≤1→(∀l:Link n,l≠e→∀c:Fin 3,b (l,c)=0)→∀r:Site n,
    ∀lift:I→LiftVector,∀σ:FrameOrder,
    (∀i j,|lift i j|≤((J+3)*L:ℕ))→2*((J+3)*L)≤n→
    ∀a:ActualFrameInput m×ℝ,‖a‖≤1→∀k:ℕ,1≤k→k≤K→
    ‖iteratedFDeriv ℝ k (rawTopNativeTwoStageActualBasedBank432 (centeredReplica (n:=n) L V) r lift σ∘
      rawTopNativeCopiedFineMarkPullback432 L b) a‖≤D^k:=by
  obtain ⟨C,hC,hB⟩:=rawTopNativeCopiedFineMarkBasedBankUniform432 K
  let D:=C*(3*(16*(J+3)+15:ℕ):ℝ)
  refine ⟨D,by unfold D; exact one_le_mul_of_one_le_of_one_le hC (by exact_mod_cast (show 1 ≤ 3*(16*(J+3)+15) by omega)),?_⟩
  intro I _ _ _ n m _ _ L hL hn V e b hb he r lift σ hLift hSize a ha k hk hkK
  have hLen(x u:I)(o:FrameOrder):(rawTopNativeCopiedFineMarkDescriptors432 L e
      (rawTopNativeBasedPairDescriptors432 (actualOrderedFrameTable r lift σ) x u o)).length≤16*(J+3)+15:=
    actualPaperActualBasedPairDescriptorRetainedStage432 L J hL hn r lift σ hLift hSize e x u o
  simpa [D] using hB I n m L V e b hb he r lift σ (16*(J+3)+15) hLen a ha k hk hkK

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualPaperNativeCopiedBasedBankUniform432
