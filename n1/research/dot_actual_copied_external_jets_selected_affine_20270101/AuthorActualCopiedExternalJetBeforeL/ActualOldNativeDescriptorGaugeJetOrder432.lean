import Step05ActualNativeInsertedPathUniformOrder432
import Step05ActualNativeLocalProductDerivativeOrder432
import Step05ActualNativeMat2StarCLM432
import Step05ActualRawTopPhysicalFaceLieSeries432Rebound
import ActualOldNativePhysicalEndpointMass432
/-! True original adjoint transporter with all actual signed path
occurrences. All-order (fixed K) arbitrary-background left-input
derivative bound. The additional conjugate path and actual color
basis are retained; no flat substitution. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1AdjointAlgebraU01
  XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualFrameCompletedProjector851
  XuGap.ActualPhysicalFlatSymbolEntry851 XuGap.ActualNativeAdjointPathLipschitz851
open scoped Matrix BigOperators Matrix.Norms.L2Operator ContDiff

def actualOldNativeDescriptorGaugeEntry432 {n:ℕ}[NeZero n]
    (U:Config n)(ds:List (RawTopNativePhysicalDescriptor432 n))(a b:Fin 3)
    (A:ActualFrameInput n):ℝ:=
  let F:=rawTopNativeInsertedWordMatrix432 U ds A
  colorCoeff (F*colorBasis b*star F) a

theorem actualOldNativeDescriptorGaugeJetOrder432(K:ℕ):
    ∃D:ℝ,1≤D∧∀(n:ℕ)[NeZero n],∀(U:Config n)(ds:List (RawTopNativePhysicalDescriptor432 n))(a b:Fin 3),
      ContDiff ℝ ⊤ (actualOldNativeDescriptorGaugeEntry432 U ds a b)∧
      ∀A:ActualFrameInput n,‖A‖≤1→∀k:ℕ,k≤K→
      ‖iteratedFDeriv ℝ k (actualOldNativeDescriptorGaugeEntry432 U ds a b) A‖≤
        ‖rawTopColorCoeffCLM432 a‖*(3*((ds.length:ℝ)+1)*D)^k:=by
  obtain ⟨D,hD,hprice⟩:=rawTopNativeInsertedWordUniformOrder432 K
  refine ⟨D,hD,?_⟩
  intro n _ U ds a b
  let F:ActualFrameInput n→Mat2:=rawTopNativeInsertedWordMatrix432 U ds
  let G:=rawTopNativeMat2StarCLM432∘F
  let H:ActualFrameInput n→Mat2:=fun _=>colorBasis b
  let fs:List (ActualFrameInput n→Mat2):=[F,H,G]
  let P:=rawTopNativeOrderedFunctionProduct432 fs
  let L:=rawTopColorCoeffCLM432 a
  have hF:ContDiff ℝ ⊤ F:=rawTopNativeInsertedWordSmooth432 _ _
  have hG:ContDiff ℝ ⊤ G:=rawTopNativeMat2StarCLM432.contDiff.comp hF
  have hH:ContDiff ℝ ⊤ H:=contDiff_const
  have hfs:∀f∈fs,ContDiff ℝ ⊤ f:=by
    intro f hf
    simp only [fs,List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl|rfl|rfl
    · exact hF
    · exact hH
    · exact hG
  have hP:ContDiff ℝ ⊤ P:=rawTopNativeOrderedFunctionProductSmoothTop432 fs hfs
  have he:actualOldNativeDescriptorGaugeEntry432 U ds a b=L∘P:=by
    funext A
    change colorCoeff (F A*colorBasis b*star (F A)) a=
      colorCoeff (F A*(H A*(G A*1))) a
    rw [show G A=star (F A) from rfl,show H A=colorBasis b from rfl]
    simp [mul_assoc]
  rw [he]
  refine ⟨L.contDiff.comp hP,?_⟩
  intro A hA k hk
  rw [L.iteratedFDeriv_comp_left ((hP.of_le (by simp)).contDiffAt) le_rfl]
  refine (L.norm_compContinuousMultilinearMap_le _).trans ?_
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  let M:=((ds.length:ℝ)+1)*D
  have hM:1≤M:=by unfold M;nlinarith [Nat.cast_nonneg (α:=ℝ) ds.length]
  have hBf (i:ℕ)(hi:i≤K):‖iteratedFDeriv ℝ i F A‖≤M^i:=by
    have h:=hprice n U ds A hA i hi
    exact h.trans (pow_le_pow_left₀ (by positivity) (by unfold M; nlinarith) _)
  have hBg(i:ℕ)(hi:i≤K):‖iteratedFDeriv ℝ i G A‖≤M^i:=by
    refine (rawTopNativeMat2StarCLM432.norm_iteratedFDeriv_comp_left
      ((hF.of_le (by simp)).contDiffAt) (x:=A) (n:=i) le_rfl).trans ?_
    exact (mul_le_mul rawTopNativeMat2StarNorm432 (hBf i hi) (norm_nonneg _) (by norm_num)).trans_eq (by ring)
  have hBh(i:ℕ)(hi:i≤K):‖iteratedFDeriv ℝ i H A‖≤M^i:=by
    by_cases hz:i=0
    · subst i;simp [H,norm_iteratedFDeriv_zero,physicalColorBasisNorm]
    · unfold H;rw [iteratedFDeriv_const_of_ne hz];simp
      positivity
  have hB:∀f∈fs,∀i:ℕ,i≤K→‖iteratedFDeriv ℝ i f A‖≤M^i:=by
    intro f hf i hi
    simp only [fs,List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl|rfl|rfl
    · exact hBf i hi
    · exact hBh i hi
    · exact hBg i hi
  have hh:=rawTopNativeOrderedLocalProductDerivativePriceOrder432 K fs A M
    (by linarith) (fun f hf=>((hfs f hf).of_le (by simp)).contDiffAt) hB k hk
  simpa [P,fs,M,mul_assoc] using hh
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeDescriptorGaugeJetOrder432
