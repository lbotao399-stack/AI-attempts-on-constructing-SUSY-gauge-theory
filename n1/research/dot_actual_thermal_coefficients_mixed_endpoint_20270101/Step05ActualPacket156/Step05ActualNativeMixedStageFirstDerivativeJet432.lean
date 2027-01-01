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
variable {E B F:Type}[NormedAddCommGroup E][NormedSpace ℝ E][NormedAddCommGroup B][NormedSpace ℝ B][NormedAddCommGroup F][NormedSpace ℝ F]

def rawTopNativeMixedStageExternalCLM432:E→L[ℝ](E×B):=
  (ContinuousLinearMap.id ℝ E).prod 0

theorem rawTopNativeMixedStageExternalNorm432:‖rawTopNativeMixedStageExternalCLM432 (E:=E) (B:=B)‖≤1:=by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro a
  change max ‖a‖ ‖(0:B)‖≤1*‖a‖
  simp

def rawTopNativeMixedStageDerivativeEvalCLM432(v:E×B):((E×B)→L[ℝ]F)→L[ℝ]F:=
  ContinuousLinearMap.apply ℝ F v

theorem rawTopNativeMixedStageDerivativeEvalNorm432(v:E×B):‖rawTopNativeMixedStageDerivativeEvalCLM432 (F:=F) v‖≤‖v‖:=by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg v)
  intro A
  change ‖A v‖≤‖v‖*‖A‖
  exact (A.le_opNorm v).trans_eq (mul_comm _ _)

def rawTopNativeMixedStageFirstDerivative432(f:E×B→F)(b:B)(a:E):F:=
  fderiv ℝ f (a,0) (0,b)

theorem rawTopNativeMixedStageFirstDerivativeJet432(f:E×B→F)(b:B)(hb:‖b‖≤1)(K:ℕ)
    (hf:ContDiffAt ℝ (K+1:ℕ∞ω) f 0)(D:ℝ)(hD:1≤D)
    (hJet:∀ j : ℕ, 1 ≤ j → j ≤ K+1 → ‖iteratedFDeriv ℝ j f 0‖≤D^j):
    ContDiffAt ℝ K (rawTopNativeMixedStageFirstDerivative432 f b) 0∧
    ∀k:ℕ,k≤K→‖iteratedFDeriv ℝ k (rawTopNativeMixedStageFirstDerivative432 f b) 0‖≤D^(k+1):=by
  let P:=rawTopNativeMixedStageExternalCLM432 (E:=E) (B:=B)
  let L:=rawTopNativeMixedStageDerivativeEvalCLM432 (F:=F) ((0:E),b)
  have hP:‖P‖≤1:=rawTopNativeMixedStageExternalNorm432
  have hV:‖((0:E),b)‖≤1:=by
    change max ‖(0:E)‖ ‖b‖≤1
    simp [hb]
  have hL:‖L‖≤1:=(rawTopNativeMixedStageDerivativeEvalNorm432 (F:=F) ((0:E),b)).trans hV
  have hDerv:ContDiffAt ℝ K (fderiv ℝ f) 0:=hf.fderiv_right_succ
  have hS:ContDiffAt ℝ K ((fderiv ℝ f)∘P) 0:=by
    have h:=hDerv
    rw [←map_zero P] at h
    exact h.comp 0 P.contDiff.contDiffAt
  have he:rawTopNativeMixedStageFirstDerivative432 f b=L∘fderiv ℝ f∘P:=rfl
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
#print axioms Step17Source.Occupied.Marked.rawTopNativeMixedStageFirstDerivativeJet432
