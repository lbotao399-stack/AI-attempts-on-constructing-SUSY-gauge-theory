import ActualOldNativeDirectSignedWordExpOpSmooth432
import ActualNativeFiniteOrderedProductJetCap432
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
  XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeSignedPathStokes948 XuGap.ActualU1GaugeAdmissionU01
open scoped Matrix BigOperators Matrix.Norms.L2Operator
noncomputable section
set_option maxRecDepth 2048
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 200000
local instance : NormedAlgebra ℝ Mat2 := NormedAlgebra.restrictScalars ℝ ℂ Mat2
theorem actualOldNativeDirectRealLineJet432
    {X:Type}[NormedAddCommGroup X][NormedSpace ℝ X]
    (A:X→Mat2)(hA:ContDiff ℝ 2 A)(v u:X):
    deriv (fun t:ℝ=>A (v+t • u)) 0=fderiv ℝ A v u ∧
    iteratedDeriv 2 (fun t:ℝ=>A (v+t • u)) 0=fderiv ℝ (fderiv ℝ A) v u u:=by
  let f:=fun t:ℝ=>v+t • u
  have hf(t:ℝ):HasDerivAt f u t:=by
    simpa [f,one_smul] using ((hasDerivAt_id t).smul_const u).const_add v
  have hd(t:ℝ):deriv (fun t:ℝ=>A (f t)) t=fderiv ℝ A (f t) u:=by
    exact (HasFDerivAt.comp_hasDerivAt t ((hA.differentiable (by norm_num) (f t)).hasFDerivAt) (hf t)).deriv
  constructor
  · simpa only [f,zero_smul,add_zero] using hd 0
  · change iteratedDeriv (1+1) (fun t:ℝ=>A (v+t • u)) 0=_
    rw [iteratedDeriv_succ,iteratedDeriv_one]
    change deriv (deriv (fun t:ℝ=>A (f t))) 0=_
    rw [show deriv (fun t:ℝ=>A (f t))=(fun t=>fderiv ℝ A (f t) u) from funext hd]
    have hfd:ContDiff ℝ 1 (fderiv ℝ A):=hA.fderiv_right (by norm_num)
    have h:=HasFDerivAt.comp_hasDerivAt (0:ℝ) ((hfd.differentiable (by norm_num) (f 0)).hasFDerivAt) (hf 0)
    have hh:=h.clm_apply (hasDerivAt_const 0 u)
    simpa only [f,Function.comp_def,zero_smul,add_zero,map_zero] using hh.deriv
theorem actualOldNativeDirectFrameOpSmooth432(s:Bool):
    ContDiff ℝ ⊤ (fun v:Fin 3→ℝ=>(if s then actualFrameExp v else star (actualFrameExp v))):=by
  apply actualOldNativeDirectMatOpSmoothOfEntry432
  intro i j
  cases s
  · simp only [Bool.false_eq_true,if_false,Matrix.star_apply]
    exact Complex.conjCLE.contDiff.comp (actualFrameExpEntrySmooth432 j i)
  · simp only [if_true]
    exact actualFrameExpEntrySmooth432 i j
local notation "V" => (Fin 3→ℝ)
theorem actualOldNativeDirectFrameJetCap432(R:ℝ):
    ∃B C:ℝ,0<B ∧ 0<C ∧ ∀(v u:Fin 3→ℝ)(s:Bool),
      ‖v‖≤R→‖u‖≤1→
      ‖deriv (fun t:ℝ=>(if s then actualFrameExp (v+t • u) else star (actualFrameExp (v+t • u)))) 0‖≤B ∧
      ‖iteratedDeriv 2 (fun t:ℝ=>(if s then actualFrameExp (v+t • u) else star (actualFrameExp (v+t • u)))) 0‖≤C:=by
  letI : NormedAddCommGroup (V→L[ℝ] Mat2):=inferInstance
  letI : NormedSpace ℝ (V→L[ℝ] Mat2):=inferInstance
  letI : NormedAddCommGroup (V→L[ℝ] V→L[ℝ] Mat2):=inferInstance
  let A:=fun s:Bool=>fun v:V=>(if s then actualFrameExp v else star (actualFrameExp v))
  let D:=fun s=>fderiv ℝ (A s)
  let DD:=fun s=>fderiv ℝ (D s)
  have hD(s):ContDiff ℝ 1 (D s):=(actualOldNativeDirectFrameOpSmooth432 s).fderiv_right (by simp)
  have hDD(s):ContDiff ℝ 0 (DD s):=(hD s).fderiv_right (by norm_num)
  have hK:IsCompact (Metric.closedBall (0:V) R):=isCompact_closedBall _ _
  have hB(s):∃b>0,∀v∈Metric.closedBall (0:V) R,‖D s v‖≤b:=by
    obtain ⟨b,hb,h⟩:∃b>0,∀z∈D s '' Metric.closedBall (0:V) R,‖z‖≤b :=
      (hK.image (hD s).continuous).isBounded.exists_pos_norm_le
    exact ⟨b,hb,fun v hv=>h _ ⟨v,hv,rfl⟩⟩
  have hC(s):∃b>0,∀v∈Metric.closedBall (0:V) R,‖DD s v‖≤b:=by
    obtain ⟨b,hb,h⟩:∃b>0,∀z∈DD s '' Metric.closedBall (0:V) R,‖z‖≤b :=
      (hK.image (hDD s).continuous).isBounded.exists_pos_norm_le
    exact ⟨b,hb,fun v hv=>h _ ⟨v,hv,rfl⟩⟩
  choose B hBp hB using hB
  choose C hCp hC using hC
  refine ⟨max (B false) (B true),max (C false) (C true),
    lt_of_lt_of_le (hBp false) (le_max_left _ _),lt_of_lt_of_le (hCp false) (le_max_left _ _),?_⟩
  intro v u s hv hu
  have hv':v∈Metric.closedBall (0:V) R:=by simpa [dist_zero_right] using hv
  have hB':B s≤max (B false) (B true):=by cases s <;> simp
  have hC':C s≤max (C false) (C true):=by cases s <;> simp
  have hjet:=actualOldNativeDirectRealLineJet432 (A s)
    ((actualOldNativeDirectFrameOpSmooth432 s).of_le (by simp)) v u
  change ‖deriv (fun t:ℝ=>A s (v+t • u)) 0‖≤_ ∧ ‖iteratedDeriv 2 (fun t:ℝ=>A s (v+t • u)) 0‖≤_
  rw [hjet.1,hjet.2]
  change ‖D s v u‖≤_ ∧ ‖DD s v u u‖≤_
  constructor
  · exact ((D s v).le_opNorm u).trans ((mul_le_mul_of_nonneg_right (hB s v hv') (norm_nonneg _)).trans
      ((mul_le_mul_of_nonneg_left hu (hBp s).le).trans (by simpa using hB')))
  · calc
      _≤‖DD s v u‖*‖u‖ := (DD s v u).le_opNorm u
      _≤(‖DD s v‖*‖u‖)*‖u‖ := mul_le_mul_of_nonneg_right ((DD s v).le_opNorm u) (norm_nonneg _)
      _≤C s:=by
        have hcu:‖DD s v‖*‖u‖≤C s:=by
          exact (mul_le_mul_of_nonneg_right (hC s v hv') (norm_nonneg _)).trans (by simpa using mul_le_mul_of_nonneg_left hu (hCp s).le)
        exact (mul_le_mul_of_nonneg_right hcu (norm_nonneg _)).trans (by simpa using mul_le_mul_of_nonneg_left hu (hCp s).le)
      _≤_:=hC'
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeDirectRealLineJet432
#print axioms Step17Source.Occupied.Marked.actualOldNativeDirectFrameJetCap432
