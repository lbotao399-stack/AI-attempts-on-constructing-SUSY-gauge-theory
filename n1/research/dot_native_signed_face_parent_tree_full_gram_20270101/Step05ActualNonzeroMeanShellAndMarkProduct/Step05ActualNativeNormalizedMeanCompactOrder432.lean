import Step05ActualOriginalNormalizedMeanGeneric432
import Step05ActualNativeBasedBankUniformJet432
import Step05ActualNativeLocalBothCompositionPrice432

/-! Original compact quaternion predictor normalization is smooth at
all nonzero actual mean matrices. Uniform K-jets on a genuine fixed
compact shell of Mat2, not merely near identity, so the off-flat
selected bond can use its true positive radius and unitary-mean cap. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
open scoped ContDiff Topology Matrix BigOperators Matrix.Norms.L2Operator

def rawTopNativeActualMeanRadiusSq432(Q:Mat2):ℝ:=(Matrix.trace (star Q*Q)).re/2

theorem rawTopNativeActualMeanRadiusSmooth432:ContDiff ℝ ⊤ rawTopNativeActualMeanRadiusSq432:=by
  have he:rawTopNativeActualMeanRadiusSq432=(fun Q:Mat2=>(∑i:Fin 2,∑j:Fin 2,((Q j i).re^2+(Q j i).im^2))/2):=by
    funext Q
    simp [rawTopNativeActualMeanRadiusSq432,Matrix.trace,Matrix.mul_apply,Matrix.star_apply,Complex.mul_re,pow_two]
  rw [he]
  apply ContDiff.div_const
  apply ContDiff.sum
  intro i _
  apply ContDiff.sum
  intro j _
  have h:ContDiff ℝ ⊤ (fun Q:Mat2=>Q j i):=(rawTopNativeMat2EntryCLM432 j i).contDiff
  exact (Complex.reCLM.contDiff.comp h).pow 2 |>.add ((Complex.imCLM.contDiff.comp h).pow 2)

theorem rawTopNativeActualNormalizedMeanSmoothNonzero432(Q:Mat2)(hQ:Q≠0):
    ContDiffAt ℝ ⊤ actualFirstProtectedNormalizedMean432 Q:=by
  let R:=rawTopNativeActualMeanRadiusSq432
  have hR:ContDiffAt ℝ ⊤ R Q:=rawTopNativeActualMeanRadiusSmooth432.contDiffAt
  have hR0:0<R Q:=actualOldPhysicalMeanRadiusPositive432 Q hQ
  have hsqrt:ContDiffAt ℝ ⊤ (fun X:Mat2=>Real.sqrt (R X)) Q:=hR.sqrt hR0.ne'
  have hcast:ContDiffAt ℝ ⊤ (fun X:Mat2=>((Real.sqrt (R X):ℝ):ℂ)) Q:=Complex.ofRealCLM.contDiff.contDiffAt.comp _ hsqrt
  have hinv:ContDiffAt ℝ ⊤ (fun X:Mat2=>((Real.sqrt (R X):ℝ):ℂ)⁻¹) Q:=hcast.inv (by exact_mod_cast (Real.sqrt_pos.2 hR0).ne')
  exact hinv.smul contDiffAt_id

theorem rawTopNativeActualNormalizedMeanCompactOrder432(K:ℕ)(m:ℝ)(hm:0<m):
    ∃C:ℝ,1≤C∧∀Q:Mat2,‖Q‖≤1→m≤rawTopNativeActualMeanRadiusSq432 Q→
      ContDiffAt ℝ ⊤ actualFirstProtectedNormalizedMean432 Q∧∀k:ℕ,k≤K→
      ‖iteratedFDeriv ℝ k actualFirstProtectedNormalizedMean432 Q‖≤C:=by
  classical
  let S:Set Mat2:=Metric.closedBall 0 1 ∩ {Q|m≤rawTopNativeActualMeanRadiusSq432 Q}
  have hClosed:IsClosed {Q:Mat2|m≤rawTopNativeActualMeanRadiusSq432 Q}:=
    isClosed_le continuous_const rawTopNativeActualMeanRadiusSmooth432.continuous
  have hCompact:IsCompact S:=(isCompact_closedBall 0 1).inter_right hClosed
  have hAt(Q:Mat2)(hQ:Q∈S):ContDiffAt ℝ ⊤ actualFirstProtectedNormalizedMean432 Q:=by
    apply rawTopNativeActualNormalizedMeanSmoothNonzero432
    intro he
    have hh:=hQ.2
    rw [he] at hh
    change m≤rawTopNativeActualMeanRadiusSq432 0 at hh
    simp [rawTopNativeActualMeanRadiusSq432] at hh
    linarith
  have hC(j:Fin (K+1)):∃B:ℝ,0≤B∧∀Q:Mat2,Q∈S→‖iteratedFDeriv ℝ j.val actualFirstProtectedNormalizedMean432 Q‖≤B:=by
    obtain ⟨B,hB⟩:∃B:ℝ,∀Q:Mat2,Q∈S→‖iteratedFDeriv ℝ j.val actualFirstProtectedNormalizedMean432 Q‖≤B:=
      hCompact.exists_bound_of_continuousOn (fun Q hQ=>((hAt Q hQ).continuousAt_iteratedFDeriv (by simp)).continuousWithinAt)
    exact ⟨max B 0,le_max_right _ _,fun Q hQ=>(hB Q hQ).trans (le_max_left _ _)⟩
  choose B hB0 hB using hC
  let C:=1+∑j:Fin (K+1),B j
  have hC1:1≤C:=by have h:0≤∑j:Fin (K+1),B j:=Finset.sum_nonneg (fun j _=>hB0 j);unfold C;linarith
  refine ⟨C,hC1,?_⟩
  intro Q hQ hRad
  have hS:Q∈S:=⟨by simpa [Metric.mem_closedBall,dist_zero_right] using hQ,hRad⟩
  refine ⟨hAt Q hS,?_⟩
  intro k hk
  let j:Fin (K+1):=⟨k,by omega⟩
  have h1:B j≤∑i:Fin (K+1),B i:=Finset.single_le_sum (f:=B) (fun i _=>hB0 i) (Finset.mem_univ j)
  exact (hB j Q hS).trans (by unfold C;linarith)

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeActualNormalizedMeanSmoothNonzero432
#print axioms Step17Source.Occupied.Marked.rawTopNativeActualNormalizedMeanCompactOrder432
