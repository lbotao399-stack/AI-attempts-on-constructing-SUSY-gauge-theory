import Step05ActualNativeLocalOccurrencePullback432
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
/-! Evaluation of an actual local full fine Fréchet jet on one
straight real direction; translate its base without commuting
different marked vector fields. -/
namespace Step17Source.Occupied.Marked
open scoped BigOperators ContDiff
noncomputable section

theorem actualOldNativeScalarLineJetBound432
    {E F:Type}[NormedAddCommGroup E][NormedSpace ℝ E]
    [NormedAddCommGroup F][NormedSpace ℝ F]
    (g:E→F)(L:F→L[ℝ]ℝ)(a:E)(B:ℝ)(hB:0≤B)
    (hg:ContDiffAt ℝ 2 g 0)(hJ:‖iteratedFDeriv ℝ 2 g 0‖≤B):
    ContDiffAt ℝ 2 (fun s:ℝ=>L (g (s•a))) 0∧
    |iteratedDeriv 2 (fun s:ℝ=>L (g (s•a))) 0|≤‖L‖*B*‖a‖^2:=by
  let P:ℝ→L[ℝ]E:=ContinuousLinearMap.toSpanSingleton ℝ a
  have hP:‖P‖≤‖a‖:=by
    apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro t
    change ‖t•a‖≤_
    rw [norm_smul,mul_comm]
  have hp0:P 0=0:=map_zero P
  have hgl:ContDiffAt ℝ 2 (g∘P) 0:=by
    have h:=hg
    rw [←hp0] at h
    exact h.comp 0 P.contDiff.contDiffAt
  have hp:‖iteratedFDeriv ℝ 2 (g∘P) 0‖≤B*‖a‖^2:=by
    rw [rawTopNativeLocalLinearJetPullback432 P g 2 hg]
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
    exact mul_le_mul hJ (pow_le_pow_left₀ (norm_nonneg _) hP _) (by positivity) hB
  let h:=L∘g∘P
  have hh:ContDiffAt ℝ 2 h 0:=L.contDiff.contDiffAt.comp _ hgl
  have hNorm:‖iteratedFDeriv ℝ 2 h 0‖≤‖L‖*B*‖a‖^2:=by
    change ‖iteratedFDeriv ℝ 2 (L∘(g∘P)) 0‖≤_
    rw [L.iteratedFDeriv_comp_left hgl (by norm_num)]
    exact (L.norm_compContinuousMultilinearMap_le _).trans
      ((mul_le_mul_of_nonneg_left hp (norm_nonneg _)).trans_eq (by ring))
  refine ⟨hh,?_⟩
  change |iteratedDeriv 2 h 0|≤_
  rw [←Real.norm_eq_abs,iteratedDeriv_eq_iteratedFDeriv]
  refine (ContinuousMultilinearMap.le_opNorm _ _).trans ?_
  simpa using hNorm

theorem actualOldNativeScalarLineJetShift432(f g:ℝ→ℝ)(s:ℝ)(B:ℝ)
    (he:∀u,g u=f (u+s))(hg:ContDiffAt ℝ 2 g 0)
    (hB:|iteratedDeriv 2 g 0|≤B):
    ContDiffAt ℝ 2 f s∧|iteratedDeriv 2 f s|≤B:=by
  have heq:g=(fun u=>f (u+s)):=funext he
  have hge:ContDiffAt ℝ 2 (fun u=>g (u-s)) s:=by
    have h0:ContDiffAt ℝ 2 g ((fun u:ℝ=>u-s) s):=by simpa only [sub_self] using hg
    have hs:ContDiffAt ℝ 2 (fun u:ℝ=>u-s) s:=contDiffAt_id.sub contDiffAt_const
    have hh:=ContDiffAt.comp (f:=fun u:ℝ=>u-s) s h0 hs
    exact hh
  have hfg:(fun u=>g (u-s))=f:=by
    funext u
    rw [he]
    congr 1
    ring
  rw [hfg] at hge
  rw [heq,iteratedDeriv_comp_add_const] at hB
  exact ⟨hge,by simpa only [zero_add] using hB⟩
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeScalarLineJetBound432
#print axioms Step17Source.Occupied.Marked.actualOldNativeScalarLineJetShift432
