import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Tactic

noncomputable section
namespace Step17Source.Occupied.Marked
open scoped BigOperators Topology
open Filter
theorem rawTopNativeFiniteOrderIteratedFDerivLineAtZero432 {Y:Type}[NormedAddCommGroup Y][NormedSpace ℝ Y]
    (f:Y→ℝ)(v:Y)(k:ℕ)(hf:ContDiffAt ℝ k f 0):
    iteratedFDeriv ℝ k (fun s:ℝ=>f (s • v)) 0 (fun _=>1)=
      iteratedFDeriv ℝ k f 0 (fun _=>v):=by
  let g:ℝ→L[ℝ]Y:=(ContinuousLinearMap.id ℝ ℝ).smulRight v
  have hfc:ContDiffWithinAt ℝ k f Set.univ 0:=hf.contDiffWithinAt
  obtain ⟨u,hu,h0,hs⟩:=hfc.contDiffOn' (m:=k) le_rfl (by simp)
  have hOn:ContDiffOn ℝ k f u:=by simpa using hs
  have hu':IsOpen (g ⁻¹' u):=hu.preimage g.continuous
  have hg0:g 0∈u:=by simpa using h0
  have hh:=g.iteratedFDerivWithin_comp_right hOn hu.uniqueDiffOn hu'.uniqueDiffOn hg0 (i:=k) le_rfl
  rw [iteratedFDerivWithin_of_isOpen _ hu' hg0,iteratedFDerivWithin_of_isOpen _ hu hg0] at hh
  have he:=congrArg (fun p:ContinuousMultilinearMap ℝ (fun _ :Fin k=>ℝ) ℝ=>p (fun _=>1)) hh
  simpa [g,Function.comp_def,ContinuousMultilinearMap.compContinuousLinearMap_apply] using he

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeFiniteOrderIteratedFDerivLineAtZero432
