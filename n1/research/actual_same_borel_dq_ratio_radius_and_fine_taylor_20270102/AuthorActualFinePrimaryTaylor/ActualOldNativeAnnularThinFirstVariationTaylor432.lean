import ActualOldNativeAnnularThinPathFirstJet432
import ActualOldNativeFrameInsertionChordCore432
import ActualOldNativeSameDirectionInsertionAdd432
import ActualOldNativeAnnularFineFaceRouteCore432
import Mathlib.Analysis.Calculus.MeanValue
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1GaugeAdmissionU01
  XuGap.ActualU1AdjointAlgebraU01 XuGap.ActualFrameCompletedProjector851
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualNativePathJetPrice851
  XuGap.ActualNativeAdjointPathLipschitz851 XuGap.ActualPhysicalRowsBuild851
open scoped Matrix BigOperators Matrix.Norms.L2Operator
open Set
noncomputable section
variable {n:ℕ}[NeZero n]

/-- The actual inserted physical group differs on every stored
link by at most twice the norm of the true local real direction.
Inverse link differences are identical by the true SU2 adjoint. -/
theorem actualOldNativeAnnularInsertedStoredDelta432(U:Config n)(w:ActualFrameInput n)
    (s:ℝ)(hs:s∈Icc (0:ℝ) 1)(e:Link n):
    let V:=actualOldPhysicalInsertedField432 U (s•w)
    ‖fundamental (V e)-fundamental (U e)‖≤2*‖w‖ ∧
    ‖fundamental ((V e)⁻¹)-fundamental ((U e)⁻¹)‖≤2*‖w‖:=by
  intro V
  let a:Fin 3→ℝ:=fun c=>w (e,c)
  have ha:‖a‖≤‖w‖:=by
    apply (pi_norm_le_iff_of_nonneg (norm_nonneg w)).mpr
    intro c
    exact norm_le_pi_norm w (e,c)
  have has:‖s•a‖≤‖w‖:=by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hs.1]
    exact (mul_le_mul_of_nonneg_left ha hs.1).trans
      ((mul_le_mul_of_nonneg_right hs.2 (norm_nonneg _)).trans_eq (one_mul _))
  let g:=actualFrameExpGroup (s•a)
  have hG:‖fundamental g-1‖≤2*‖w‖:=by
    rw [norm_sub_rev,fundamentalChordNorm]
    exact (actualOldNativeFrameInsertionChord432 (s•a)).trans (mul_le_mul_of_nonneg_left has (by norm_num))
  have he:fundamental (V e)-fundamental (U e)=(fundamental g-1)*fundamental (U e):=by
    change fundamental (g*U e)-fundamental (U e)=_
    rw [fund_mul,sub_mul,one_mul]
  have hV:‖fundamental (V e)-fundamental (U e)‖≤2*‖w‖:=by
    rw [he]
    refine (norm_mul_le _ _).trans ?_
    rw [fund_norm_one,mul_one]
    exact hG
  refine ⟨hV,?_⟩
  rw [fund_inv,fund_inv,←star_sub,norm_star]
  exact hV

/-- Original real additive color input has local operator norm at
most three times the actual sup color norm, before period. -/
theorem actualOldNativePhysicalLieInputNorm432(w:ActualFrameInput n)(e:Link n):
    ‖actualOldPhysicalLieInput432 w e‖≤3*‖w‖:=by
  unfold actualOldPhysicalLieInput432 actualFrameLie
  refine (norm_sum_le _ _).trans ?_
  calc
    _≤∑c:Fin 3,‖w‖:=Finset.sum_le_sum (fun c _=>by
      rw [norm_smul,physicalColorBasisNorm,mul_one,Complex.norm_real]
      exact norm_le_pi_norm w (e,c))
    _=3*‖w‖:=by simp

private theorem actualOldNativeShiftDerivative432 (F:ℝ→ℝ)(v s:ℝ)
    (h:HasDerivAt F v 0):HasDerivAt (fun t=>F (t-s)) v s:=by
  have hshift:HasDerivAt (fun t:ℝ=>t-s) 1 s:=(hasDerivAt_id s).sub_const s
  have ht:=h.comp_of_eq s hshift (show (0:ℝ)=s-s by ring)
  simpa only [Function.comp_def,mul_one] using ht

set_option maxHeartbeats 1500000 in
/-- A thin, independent proof of the original four-edge fine
Taylor estimate from native first-jet variation along the actual
real physical arc. No ambient all-order Step05 composition,
no extra dimension or reordering of distinct directions. -/
theorem actualOldNativeAnnularThinPhysicalFineTaylor432(U:Config n)(w:ActualFrameInput n)
    (x:Site n)(μ ν:Fin 4)(c:Fin 3):
    |faceK (actualOldPhysicalInsertedField432 U w) x μ ν c-faceK U x μ ν c-
      ∑q:Link n×Fin 3,w q*actualNativeCurvatureJet U x μ ν q.1 q.2 c|≤96*‖w‖^2:=by
  let p:=nativeSelectedFaceRoute μ ν
  let V:=fun s:ℝ=>actualOldPhysicalInsertedField432 U (s•w)
  let X:=actualOldPhysicalLieInput432 w
  let f:=fun s:ℝ=>faceK (V s) x μ ν c
  let f1:=fun s:ℝ=>colorCoeff (pathJet (V s) X x p 1) c
  have hDeriv(s:ℝ):HasDerivAt f (f1 s) s:=by
    have hd:=actualOldNativeColorCoeffLineDeriv432
      (fun t:ℝ=>actualFramePathMatrix (V s) (t•w) x p)
      (pathJet (V s) X x p 1) 0 c (actualOldPhysicalPathJetOne432 (V s) w x p)
    have hcomp:=actualOldNativeShiftDerivative432 _ (f1 s) s hd
    have he:(fun t:ℝ=>colorCoeff (actualFramePathMatrix (V s) ((t-s)•w) x p) c)=f:=by
      funext t
      unfold f V faceK
      rw [actualOldNativeAnnularFramePathGroupThin432,actualOldNativeAnnularFineFaceRoute432,
        actualOldNativeSameDirectionInsertionAdd432,sub_add_cancel]
      rfl
    rw [he] at hcomp
    exact hcomp
  have hf0:V 0=U:=by simp [V,actualOldPhysicalInsertedFieldZero432]
  have hJ(s:ℝ)(hs:s∈Icc (0:ℝ) 1):|f1 s-f1 0|≤96*‖w‖^2:=by
    have h:=actualOldLocalPathJetDeltaOne432 (V s) U X x p (3*‖w‖) (2*‖w‖)
      (by positivity) (by positivity) (actualOldNativePhysicalLieInputNorm432 w)
      (fun e _=>actualOldNativeAnnularInsertedStoredDelta432 U w s hs e)
    have hcolor:=actualOldColorCoeffNorm432 (pathJet (V s) X x p 1-pathJet U X x p 1) c
    have hsub:colorCoeff (pathJet (V s) X x p 1-pathJet U X x p 1) c=
        colorCoeff (pathJet (V s) X x p 1) c-colorCoeff (pathJet U X x p 1) c:=by
      have hh:=colorCoeff_add (pathJet (V s) X x p 1-pathJet U X x p 1) (pathJet U X x p 1) c
      rw [sub_add_cancel] at hh
      linarith
    rw [hsub] at hcolor
    unfold f1
    rw [hf0]
    refine hcolor.trans (h.trans_eq ?_)
    have hp:p.length=4:=by simp [p,nativeSelectedFaceRoute]
    rw [hp]
    push_cast
    ring
  let R:=fun s:ℝ=>f s-f 0-s*f1 0
  have hR:∀s∈Icc (0:ℝ) 1,HasDerivWithinAt R (f1 s-f1 0) (Icc (0:ℝ) 1) s:=by
    intro s hs
    have h:=((hDeriv s).sub_const (f 0)).sub ((hasDerivAt_id (𝕜:=ℝ) s).mul_const (f1 0))
    rw [one_mul] at h
    exact h.hasDerivWithinAt
  have h:=norm_image_sub_le_of_norm_deriv_le_segment_01' hR
    (fun s hs=>by simpa only [Real.norm_eq_abs] using hJ s (Ico_subset_Icc_self hs))
  have hd:f1 0=∑q:Link n×Fin 3,w q*actualNativeCurvatureJet U x μ ν q.1 q.2 c:=by
    unfold f1
    rw [hf0]
    exact actualOldNativePhysicalFirstJetSum432 U w x μ ν c
  simpa only [Real.norm_eq_abs,R,f,V,hf0,one_smul,sub_self,zero_mul,sub_zero,one_mul,hd] using h
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeAnnularInsertedStoredDelta432
#print axioms Step17Source.Occupied.Marked.actualOldNativePhysicalLieInputNorm432
#print axioms Step17Source.Occupied.Marked.actualOldNativeAnnularThinPhysicalFineTaylor432
