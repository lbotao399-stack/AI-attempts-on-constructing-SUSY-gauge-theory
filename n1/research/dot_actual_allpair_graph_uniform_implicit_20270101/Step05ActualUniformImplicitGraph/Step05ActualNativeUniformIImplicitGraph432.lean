import Step05ActualNativeUniformICompletedYJet432
import Step05ActualNativeUniformIVerticalLower432
import Step05ActualNativeImplicitUniformOrder432

/-! True high-order implicit graph derivative bound uniform in the
actual finite based frame roster I. No compact constants depending on
I: exact normalized actual completed-Y jets and actual vertical H
lower bound feed the generic exact higher implicit recurrence.
Local ψ must solve the actual Y germ at the chosen weak base. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualFrameCompletedProjector851
open scoped Matrix BigOperators Matrix.Norms.Operator ContDiff
open Filter Topology
set_option maxHeartbeats 1800000

theorem rawTopNativeActualUniformIImplicitGraph432(K:ℕ):
    ∃r B:ℝ,0<r∧1≤B∧∀(I:Type)[Fintype I][Nonempty I][DecidableEq I],
      ∀(A:ActualOldBasedMatrixBank432 I)(ψ:ActualOldBasedMatrixBank432 I→FrameVec I),
      ‖A-actualOldBasedFlatBank432 (I:=I)‖<r→‖ψ A‖<r→ContDiffAt ℝ K ψ A→
      (∀ᶠ A' in 𝓝 A,actualOldBasedFrameY432 A' (ψ A')=0)→
      ∀k:ℕ,1≤k→k≤K→
      ‖iteratedFDeriv ℝ k (fun a:ActualOldBasedMatrixBank432 I=>(a,ψ a)) A‖≤B:=by
  obtain ⟨rY,C,hrY,hC,hY⟩:=rawTopNativeActualCompletedYUniformI432 K
  obtain ⟨rH,hrH,hH⟩:=rawTopNativeActualVerticalUniformLower432
  obtain ⟨B,hB,hψ⟩:=rawTopNativeImplicitGraphUniformOrder432 K C 2 (by linarith) (by norm_num)
  let r:=min rY rH
  refine ⟨r,B,lt_min hrY hrH,hB,?_⟩
  intro I _ _ _ A ψ hA hz hs he
  let Y:=fun az:ActualOldBasedMatrixBank432 I×FrameVec I=>actualOldBasedFrameY432 az.1 az.2
  have hAz:‖(A,ψ A)-(actualOldBasedFlatBank432 (I:=I),0)‖≤rY:=by
    change max ‖A-actualOldBasedFlatBank432‖ ‖ψ A-0‖≤rY
    rw [sub_zero]
    exact max_le (hA.le.trans (min_le_left _ _)) (hz.le.trans (min_le_left _ _))
  exact hψ (ActualOldBasedMatrixBank432 I) (FrameVec I) Y ψ A hs
    (actualOldBasedFrameYSmooth432.contDiffAt.of_le (by simp)) he
    (fun j hj1 hj=>hY I (A,ψ A) hAz j hj1 hj)
    (fun v=>hH I A (ψ A) v (hA.trans_le (min_le_right _ _)) (hz.trans_le (min_le_right _ _)))

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeActualUniformIImplicitGraph432
