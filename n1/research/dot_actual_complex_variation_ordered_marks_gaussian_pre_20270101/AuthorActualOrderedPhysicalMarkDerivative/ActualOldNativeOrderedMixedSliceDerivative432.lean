import Step05ActualNativeLocalLinearJetNormAt432
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
/-! Exact ordered mixed derivative receiver for a smooth
multi-parameter physical trajectory. The first scalar mark is
varied before the remaining parameter chart. No commuting vector
fields; derivative of the tail slice is the next iterated full
jet with the first direction prepended. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open scoped Topology ContDiff
open Filter
variable {E Fout:Type}[NormedAddCommGroup E][NormedSpace ℝ E]
  [NormedAddCommGroup Fout][NormedSpace ℝ Fout]

theorem actualOldNativeOrderedMixedSliceDerivative432
    (H:ℝ×E→Fout)(k:ℕ)(v:Fin k→E)
    (hH:ContDiffAt ℝ (k+1:ℕ∞ω) H 0):
    HasDerivAt
      (fun t:ℝ=>iteratedFDeriv ℝ k (fun y:E=>H (t,y)) 0 v)
      (iteratedFDeriv ℝ (k+1) H 0
        (Fin.cons ((1:ℝ),(0:E)) (fun i:Fin k=>((0:ℝ),v i)))) 0:=by
  let P:E→L[ℝ](ℝ×E):=(0:E→L[ℝ]ℝ).prod (ContinuousLinearMap.id ℝ E)
  let w:Fin k→ℝ×E:=fun i=>((0:ℝ),v i)
  let G:=fun t:ℝ=>iteratedFDeriv ℝ k H (t,0) w
  have hU : ContDiffWithinAt ℝ (k+1:ℕ∞ω) H Set.univ 0 := hH.contDiffWithinAt
  obtain ⟨s,hs,h0,hOn0⟩:=hU.contDiffOn' (m:=(k+1:ℕ∞ω)) le_rfl (by simp)
  have hOn : ContDiffOn ℝ (k+1:ℕ∞ω) H s := by simpa using hOn0
  have hcont:ContinuousAt (fun t:ℝ=>(t,(0:E))) 0:=continuousAt_id.prodMk continuousAt_const
  have hnear:∀ᶠ t in 𝓝 (0:ℝ),(t,(0:E))∈s:=
    hcont.tendsto.eventually (hs.mem_nhds h0)
  have he:(fun t:ℝ=>iteratedFDeriv ℝ k (fun y:E=>H (t,y)) 0 v)=ᶠ[𝓝 0]G:=by
    filter_upwards [hnear] with t ht
    have hAt:ContDiffAt ℝ k H (t,0):=(hOn.contDiffAt (hs.mem_nhds ht)).of_le (by simp)
    let F:=fun z:ℝ×E=>H ((t,0)+z)
    have hF:ContDiffAt ℝ k F 0:=by
      have hc:ContDiffAt ℝ k (fun _ : ℝ×E=>(t,(0:E))) 0:=contDiffAt_const
      have hi:ContDiffAt ℝ k (fun z:ℝ×E=>z) 0:=contDiffAt_id
      have ha:ContDiffAt ℝ k (fun z:ℝ×E=>(t,0)+z) 0:=hc.add hi
      exact (show ContDiffAt ℝ k H ((t,0)+(0:ℝ×E)) by simpa using hAt).comp _ ha
    have hh:=rawTopNativeLocalLinearJetPullbackAt432 P F 0 k
      (by simpa only [map_zero] using hF)
    have hF0:iteratedFDeriv ℝ k F (P 0)=iteratedFDeriv ℝ k H (t,0):=by
      rw [map_zero]
      unfold F
      rw [iteratedFDeriv_comp_add_left,add_zero]
    rw [hF0] at hh
    have hcompose:(fun y:E=>H (t,y))=F∘P:=by funext y; simp [F,P]
    rw [hcompose,hh]
    rfl
  have hD: DifferentiableAt ℝ (iteratedFDeriv ℝ k H) 0:=
    hH.differentiableAt_iteratedFDeriv (by
      simpa only [Nat.cast_add,Nat.cast_one] using (Nat.cast_lt.2 k.lt_succ_self : (k:ℕ∞ω)<((k+1:ℕ):ℕ∞ω)))
  have hEval:=hD.hasFDerivAt.continuousMultilinear_apply_const w
  have hT:HasDerivAt (fun t:ℝ=>(t,(0:E))) ((1:ℝ),(0:E)) 0:=
    (hasDerivAt_id (0:ℝ)).prodMk (hasDerivAt_const _ _)
  have hG:=hEval.comp_hasDerivAt_of_eq 0 hT rfl
  have hval:iteratedFDeriv ℝ (k+1) H 0 (Fin.cons ((1:ℝ),(0:E)) w)=
      fderiv ℝ (iteratedFDeriv ℝ k H) 0 ((1:ℝ),(0:E)) w:=by
    rw [iteratedFDeriv_succ_apply_left]
    rfl
  change HasDerivAt G (fderiv ℝ (iteratedFDeriv ℝ k H) 0 ((1:ℝ),(0:E)) w) 0 at hG
  rw [←hval] at hG
  exact hG.congr_of_eventuallyEq he
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeOrderedMixedSliceDerivative432
