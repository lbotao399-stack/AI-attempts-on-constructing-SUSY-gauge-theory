import Step05ActualNativeTwoStageBasedBankUniformOrder432
import Step05ActualNativeFixedOuterCompactOrder432

/-! Original actual fixed ambient implicit based-frame branch ψ on
its genuine compact small-bank neighborhood. Two physical independent
left insertions retain every original selected path factor. Derivative
price through arbitrary fixed K (notably K=7 for U03 DQ) is fixed
before all periods. Actual Borel reentry at weak field is separate. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualFrameCompletedProjector851
open XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualNativeCanonicalLiftPath851
open scoped Matrix.Norms.L2Operator ContDiff Topology BigOperators
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]
local notation "F"=>ActualOldBasedMatrixBank432 I
local notation "Z"=>FrameVec I

theorem rawTopNativeTwoStageBasedBranchCompactOrder432(ψ:F→Z)
    (h0:ψ actualOldBasedFlatBank432=0)(hψ:ContDiffAt ℝ ⊤ ψ actualOldBasedFlatBank432)(K:ℕ):
    ∃r C D:ℝ,0<r∧1≤C∧1≤D∧∀(n:ℕ)[NeZero n],∀(U:Config n)(x:Site n)(lift:I→LiftVector)(σ:FrameOrder)(P:ℕ),
       (∀i j,|lift i j|≤(P:ℤ))→∀p:ActualFrameInput n×ActualFrameInput n,‖p‖≤1→
       ‖rawTopNativeTwoStageActualBasedBank432 U x lift σ p-actualOldBasedFlatBank432‖≤r→
       ‖ψ (rawTopNativeTwoStageActualBasedBank432 U x lift σ p)‖≤1∧
       ContDiffAt ℝ K (ψ∘rawTopNativeTwoStageActualBasedBank432 U x lift σ) p∧
       (∀ k : ℕ,k≤K→‖iteratedFDeriv ℝ k (ψ∘rawTopNativeTwoStageActualBasedBank432 U x lift σ) p‖≤
         k.factorial*C*(D*(48*P:ℝ))^k):=by
  obtain ⟨r,C,hr,hC,hOuter⟩:=rawTopNativeFixedOuterCompactOrder432 ψ actualOldBasedFlatBank432 hψ K
  obtain ⟨D,hD,hBank⟩:=rawTopNativeTwoStageActualBasedBankUniformOrder432 K
  have hN:{y:F|‖ψ y‖<1}∈𝓝 actualOldBasedFlatBank432:=by
    have h:ContinuousAt ψ actualOldBasedFlatBank432:=hψ.continuousAt
    exact h.norm.eventually_lt continuousAt_const (by rw [h0,norm_zero];norm_num)
  obtain ⟨r0,hr0,hBall⟩:=Metric.mem_nhds_iff.mp hN
  let ε:=min r (r0/2)
  have hε:0<ε:=lt_min hr (by linarith)
  refine ⟨ε,C,D,hε,hC,hD,?_⟩
  intro n _ U x lift σ P hLift p hp hclose
  let B:=rawTopNativeTwoStageActualBasedBank432 U x lift σ
  have hclose':‖B p-actualOldBasedFlatBank432‖≤r:=hclose.trans (min_le_left _ _)
  have hCloseSmall:‖B p-actualOldBasedFlatBank432‖<r0:=lt_of_le_of_lt (hclose.trans (min_le_right _ _)) (by linarith)
  have hSmall:‖ψ (B p)‖≤1:=(hBall (by simpa [Metric.mem_ball,dist_eq_norm] using hCloseSmall)).le
  have hO:=hOuter (B p) (by simpa only [dist_eq_norm] using hclose')
  have hB:ContDiffAt ℝ K B p:=(rawTopNativeTwoStageActualBasedBankSmooth432 U x lift σ).contDiffAt.of_le (by simp)
  refine ⟨hSmall,hO.1.comp p hB,?_⟩
  intro k hk
  exact rawTopNativeLocalBothCompositionPrice432 B ψ p k (hB.of_le (by exact_mod_cast hk))
    (hO.1.of_le (by exact_mod_cast hk)) C (D*(48*P:ℝ)) (fun j hj=>hO.2 j (hj.trans hk))
    (fun j hj hjk=>hBank I n U x lift σ P hLift p hp j hj (hjk.trans hk))


end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeTwoStageBasedBranchCompactOrder432
