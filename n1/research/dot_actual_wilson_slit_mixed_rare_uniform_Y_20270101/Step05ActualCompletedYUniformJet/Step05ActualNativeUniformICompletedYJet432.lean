import Step05ActualNativeUniformICompletedYRead432
import Step05ActualNativeUniformIProjectedJetCap432

/-! Actual completed frame equation Y, all positive order joint jets
uniform before frame roster I and period/L. The true scaled gradient
normalized role mean avoids |I| cost, and actual frameP and complement
matrix maps act by their established sup norm. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualFrameCompletedProjector851
open scoped BigOperators Matrix Matrix.Norms.Operator ContDiff
open Filter Topology
set_option maxHeartbeats 2000000
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]
local notation "Z"=>FrameVec I
local notation "B"=>ActualOldBasedMatrixBank432 I
local notation "X"=>B×Z

theorem rawTopNativeActualCompletedYUniformI432(K:ℕ):
    ∃r C:ℝ,0<r∧1≤C∧∀(I:Type)[Fintype I][Nonempty I][DecidableEq I],
      ∀az:ActualOldBasedMatrixBank432 I×FrameVec I,‖az-(actualOldBasedFlatBank432 (I:=I),0)‖≤r→
      ∀k:ℕ,1≤k→k≤K→‖iteratedFDeriv ℝ k (fun az:ActualOldBasedMatrixBank432 I×FrameVec I=>actualOldBasedFrameY432 az.1 az.2) az‖≤C:=by
  obtain ⟨r,C,hr,hC,hG⟩:=rawTopNativeActualGradientScaledUniformI432 K
  have hn:0≤4*C*2^K:=by positivity
  have hC4:0≤4*C:=by positivity
  refine ⟨r/2,4*C*2^K+1,by positivity,by linarith,?_⟩
  intro I _ _ _ az haz k hk1 hk
  let P:ActualOldBasedMatrixBank432 I×FrameVec I→L[ℝ](ActualOldBasedMatrixBank432 I×FrameVec I):=rawTopNativeActualJointFrameProjection432 (I:=I)
  let G:ActualOldBasedMatrixBank432 I×FrameVec I→FrameVec I:=rawTopNativeActualGradientScaled432 (I:=I)
  let Q:FrameVec I→L[ℝ]FrameVec I:=actualOldFrameMatrixMap432 (frameP (I:=I))
  let R:ActualOldBasedMatrixBank432 I×FrameVec I→L[ℝ]FrameVec I:=rawTopNativeActualJointFrameComplement432 (I:=I)
  let z0:ActualOldBasedMatrixBank432 I×FrameVec I:=(actualOldBasedFlatBank432,0)
  have hP:‖P‖≤2:=rawTopNativeActualJointFrameProjectionNorm432
  have hQ:‖Q‖≤2:=(rawTopNativeActualFrameMatrixMapNorm432 _).trans actualOldNativeFramePNorm432
  have hR:‖R‖≤1:=rawTopNativeActualJointFrameComplementNorm432
  have h0:P z0=z0:=by
    apply Prod.ext
    · rfl
    · change Q 0=0;rw [map_zero]
  have hPa:‖P az-z0‖≤r:=by
    have he:P az-z0=P (az-z0):=by
      have hsub: P (az-z0)=P az-P z0:=P.map_sub az z0
      rw [h0] at hsub
      exact hsub.symm
    rw [he]
    calc
      _≤‖P‖*‖az-z0‖:=P.le_opNorm _
      _≤2*(r/2):=mul_le_mul hP haz (norm_nonneg _) (by norm_num)
      _=r:=by ring
  have hGk:ContDiff ℝ k G:=(rawTopNativeActualGradientScaledSmooth432 (I:=I)).of_le (by simp)
  have hEq:(fun az:ActualOldBasedMatrixBank432 I×FrameVec I=>actualOldBasedFrameY432 az.1 az.2)=
      (Q∘G∘P)+(R:ActualOldBasedMatrixBank432 I×FrameVec I→FrameVec I):=rawTopNativeActualCompletedYScaledRead432
  rw [hEq]
  have hp2:(2:ℝ)^k≤2^K:=pow_le_pow_right₀ (by norm_num) hk
  have hLast:4*C*2^k+1≤4*C*2^K+1:=add_le_add (mul_le_mul_of_nonneg_left hp2 hC4) le_rfl
  exact (rawTopNativeProjectedJetCap432 P Q R G az k hk1 C (by linarith)
    hP hQ hR hGk (hG I (P az) hPa k hk)).trans
      hLast


end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeActualCompletedYUniformI432
