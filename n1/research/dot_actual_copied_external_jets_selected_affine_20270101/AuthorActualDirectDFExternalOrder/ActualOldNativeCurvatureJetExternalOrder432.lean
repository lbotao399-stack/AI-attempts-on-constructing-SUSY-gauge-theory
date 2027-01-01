import ActualOldNativeCurvatureJetTwoStageReentry432
import Step05ActualNativeTwoStageFirstDerivativeJet432
import Step05ActualRawTopPhysicalFaceLieSeries432Rebound
import ActualOldNativePhysicalRowReadSupport432
/-! Actual original direct DF coefficient has all fixed external
jet orders on the true physical left-input chart. Genuine exact
two-stage face word, independent marked physical basis fine input,
actual first pathJet, and fixed four-link support. No period
or numerical moving support factor. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualFrameCompletedProjector851
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualU1AdjointAlgebraU01
  XuGap.ActualNativePathJetPrice851
open scoped Matrix BigOperators Matrix.Norms.L2Operator ContDiff

theorem actualOldNativeCurvatureJetExternalOrder432(K:ℕ):
    ∃D:ℝ,1≤D∧∀(N:ℕ+)[NeZero N.val],
      ∀(U:Config N.val)(x:Site N.val)(μ ν:Fin 4)(q:ActualOldDirectCol432 N)(c:Fin 3),
      ContDiffAt ℝ K (fun a:ActualFrameInput N.val=>actualNativeCurvatureJet
        (actualOldPhysicalInsertedField432 U a) x μ ν q.1 q.2 c) 0∧
      ∀k:ℕ,k≤K→
        ‖iteratedFDeriv ℝ k (fun a:ActualFrameInput N.val=>actualNativeCurvatureJet
          (actualOldPhysicalInsertedField432 U a) x μ ν q.1 q.2 c) 0‖≤
          ‖rawTopColorCoeffCLM432 c‖*(12*D)^(k+1):=by
  obtain ⟨D,hD,hjet⟩:=rawTopNativeTwoStageWordUniformOrder432 (K+1)
  refine ⟨D,hD,?_⟩
  intro N _ U x μ ν q c
  let b:=actualOldDirectFrameInput432 N q
  let p:=nativeSelectedFaceRoute μ ν
  let F:=rawTopNativeTwoStageWordMatrix432 U (rawTopNativePathDescriptors432 x p)
  have hF:ContDiff ℝ ⊤ F:=rawTopNativeTwoStageWordSmooth432 _ _
  have hb:‖b‖≤1:=by
    apply (pi_norm_le_iff_of_nonneg (by norm_num:0≤(1:ℝ))).mpr
    intro i;unfold b actualOldDirectFrameInput432
    split <;> norm_num
  have h12:1≤12*D:=by linarith
  have hJ(j:ℕ)(h1:1≤j)(hj:j≤K+1):‖iteratedFDeriv ℝ j F 0‖≤(12*D)^j:=by
    have h:=hjet N.val U (rawTopNativePathDescriptors432 x p) 0 (by simp) j hj
    rw [rawTopNativePathDescriptorLength432] at h
    have hp:p.length=4:=by simp [p,nativeSelectedFaceRoute]
    rw [hp] at h
    simpa [F,mul_pow] using h
  have h:=rawTopNativeTwoStageFirstDerivativeJet432 F b hb K
    ((hF.of_le (by simp)).contDiffAt) (12*D) h12 hJ
  let L:=rawTopColorCoeffCLM432 c
  let G:=rawTopNativeTwoStageFirstDerivative432 F b
  have he:(fun a:ActualFrameInput N.val=>actualNativeCurvatureJet
      (actualOldPhysicalInsertedField432 U a) x μ ν q.1 q.2 c)=L∘G:=by
    funext a
    exact actualOldNativeCurvatureJetTwoStageReentry432 N U x μ ν q c a
  rw [he]
  refine ⟨L.contDiff.contDiffAt.comp _ h.1,?_⟩
  intro k hk
  exact (L.norm_iteratedFDeriv_comp_left h.1 (x:=0) (n:=k) (by exact_mod_cast hk)).trans
    (mul_le_mul_of_nonneg_left (h.2 k hk) (norm_nonneg _))

variable (N:ℕ+)
local instance : NeZero N.val:=⟨N.ne_zero⟩
theorem actualOldNativeCurvatureJetExternalFixedSupport432
    (U:Config N.val)(f:RegisteredFace N.val)(q:ActualOldDirectCol432 N)(c:Fin 3)
    (h:q.1∉actualOldOrdinaryFacePotential432 f):
    (fun a:ActualFrameInput N.val=>actualNativeCurvatureJet (actualOldPhysicalInsertedField432 U a)
      f.1 (orderedFaceAxis f.2 0) (orderedFaceAxis f.2 1) q.1 q.2 c)=(fun _=>0):=by
  funext a
  exact actualOldNativeFinePhysicalReadOutside432 N (actualOldPhysicalInsertedField432 U a) f q c h

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeCurvatureJetExternalOrder432
#print axioms Step17Source.Occupied.Marked.actualOldNativeCurvatureJetExternalFixedSupport432
