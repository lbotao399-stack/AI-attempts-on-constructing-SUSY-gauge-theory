import Step05ActualNativeLocalLinearJetNormAt432
import Step05ActualNativeUniformILinearPositiveJet432
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.Operations

noncomputable section
namespace Step17Source.Occupied.Marked
open scoped ContDiff BigOperators

theorem rawTopNativeProjectedJetCap432 {E F : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (P:E→L[ℝ]E)(Q:F→L[ℝ]F)(R:E→L[ℝ]F)(G:E→F)(x:E)
    (k:ℕ)(hk:1≤k)(C:ℝ)(hC:0≤C)
    (hP:‖P‖≤2)(hQ:‖Q‖≤2)(hR:‖R‖≤1)
    (hG:ContDiff ℝ k G)(hcap:‖iteratedFDeriv ℝ k G (P x)‖≤2*C):
    ‖iteratedFDeriv ℝ k ((Q∘G∘P)+(R:E→F)) x‖≤4*C*2^k+1:=by
  have hPcomp:ContDiff ℝ k (G∘P):=hG.comp P.contDiff
  have hMain:‖iteratedFDeriv ℝ k (Q∘G∘P) x‖≤4*C*2^k:=by
    refine (Q.norm_iteratedFDeriv_comp_left hPcomp.contDiffAt (x:=x) (n:=k) le_rfl).trans ?_
    have hPull:‖iteratedFDeriv ℝ k (G∘P) x‖≤(2*C)*2^k:=by
      rw [rawTopNativeLocalLinearJetPullbackAt432 P G x k hG.contDiffAt]
      refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
      simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
      exact mul_le_mul hcap (pow_le_pow_left₀ (norm_nonneg _) hP _) (by positivity) (by positivity)
    exact (mul_le_mul hQ hPull (norm_nonneg _) (by norm_num)).trans_eq (by ring)
  have hRem:‖iteratedFDeriv ℝ k R x‖≤1:=(rawTopNativeLinearMapPositiveJetCap432 R x k hk).trans hR
  rw [iteratedFDeriv_add (Q.contDiff.comp hPcomp) R.contDiff]
  exact (norm_add_le _ _).trans (add_le_add hMain hRem)

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeProjectedJetCap432
