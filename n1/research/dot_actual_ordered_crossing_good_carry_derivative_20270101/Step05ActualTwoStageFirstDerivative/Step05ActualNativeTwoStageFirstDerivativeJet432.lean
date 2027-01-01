import Step05ActualNativeLocalLinearJetNormAt432
import Step05ActualNativeLocalOccurrencePullback432
import Step05ActualNativeMat2StarCLM432

/-! A mixed direct derivative of the true independent two-stage chart:
external a and marked fine b are independent. The exact currying norm
identity makes a kth external derivative of the first b derivative
cost the (k+1)-st actual full jet, not a finite-difference callback. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01
open scoped BigOperators ContDiff Topology Matrix.Norms.L2Operator
variable {E F:Type}[NormedAddCommGroup E][NormedSpace ℝ E][NormedAddCommGroup F][NormedSpace ℝ F]

def rawTopNativeTwoStageExternalCLM432:E→L[ℝ](E×E):=
  (ContinuousLinearMap.id ℝ E).prod 0

theorem rawTopNativeTwoStageExternalNorm432:‖rawTopNativeTwoStageExternalCLM432 (E:=E)‖≤1:=by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro a
  change max ‖a‖ ‖(0:E)‖≤1*‖a‖
  simp

def rawTopNativeMat2DerivativeEvalCLM432(v:E×E):((E×E)→L[ℝ]F)→L[ℝ]F:=
  ContinuousLinearMap.apply ℝ F v

theorem rawTopNativeMat2DerivativeEvalNorm432(v:E×E):‖rawTopNativeMat2DerivativeEvalCLM432 (F:=F) v‖≤‖v‖:=by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg v)
  intro A
  change ‖A v‖≤‖v‖*‖A‖
  exact (A.le_opNorm v).trans_eq (mul_comm _ _)

def rawTopNativeTwoStageFirstDerivative432(f:E×E→F)(b:E)(a:E):F:=
  fderiv ℝ f (a,0) (0,b)

theorem rawTopNativeTwoStageFirstDerivativeJet432(f:E×E→F)(b:E)(hb:‖b‖≤1)(K:ℕ)
    (hf:ContDiffAt ℝ (K+1:ℕ∞ω) f 0)(D:ℝ)(hD:1≤D)
    (hJet:∀ j : ℕ, 1 ≤ j → j ≤ K+1 → ‖iteratedFDeriv ℝ j f 0‖≤D^j):
    ContDiffAt ℝ K (rawTopNativeTwoStageFirstDerivative432 f b) 0∧
    ∀k:ℕ,k≤K→‖iteratedFDeriv ℝ k (rawTopNativeTwoStageFirstDerivative432 f b) 0‖≤D^(k+1):=by
  let P:=rawTopNativeTwoStageExternalCLM432 (E:=E)
  let L:=rawTopNativeMat2DerivativeEvalCLM432 (F:=F) ((0:E),b)
  have hP:‖P‖≤1:=rawTopNativeTwoStageExternalNorm432
  have hV:‖((0:E),b)‖≤1:=by
    change max ‖(0:E)‖ ‖b‖≤1
    simp [hb]
  have hL:‖L‖≤1:=(rawTopNativeMat2DerivativeEvalNorm432 (F:=F) ((0:E),b)).trans hV
  have hDerv:ContDiffAt ℝ K (fderiv ℝ f) 0:=hf.fderiv_right_succ
  have hS:ContDiffAt ℝ K ((fderiv ℝ f)∘P) 0:=by
    have h:=hDerv
    rw [←map_zero P] at h
    exact h.comp 0 P.contDiff.contDiffAt
  have he:rawTopNativeTwoStageFirstDerivative432 f b=L∘fderiv ℝ f∘P:=rfl
  rw [he]
  refine ⟨L.contDiff.contDiffAt.comp _ hS,?_⟩
  intro k hk
  refine (L.norm_iteratedFDeriv_comp_left hS (x:=0) (n:=k) (by exact_mod_cast hk)).trans ?_
  have h1:‖iteratedFDeriv ℝ k ((fderiv ℝ f)∘P) 0‖≤‖iteratedFDeriv ℝ k (fderiv ℝ f) 0‖:=
    rawTopNativeLocalLinearJetNorm432 P hP _ k (hDerv.of_le (by exact_mod_cast hk))
  have h2:‖iteratedFDeriv ℝ k (fderiv ℝ f) 0‖≤D^(k+1):=by
    rw [norm_iteratedFDeriv_fderiv]
    exact hJet (k+1) (by omega) (by omega)
  exact (mul_le_of_le_one_left (norm_nonneg _) hL).trans (h1.trans h2)

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeTwoStageFirstDerivativeJet432
