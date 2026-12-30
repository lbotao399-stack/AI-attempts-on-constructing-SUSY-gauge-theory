import Recon.Stmt.PoincareParts
import Mathlib.Analysis.Convolution

/-! # `ParamSmooth`: an integral over a compact set is smooth in the parameter

It is the convolution with the constant function 1, at the point 0. -/

noncomputable section

open scoped ContDiff Topology
open MeasureTheory Set GoT

namespace Recon

theorem paramSmooth : ParamSmooth := by
  intro E _ _ n O Q h oO cQ sm z
  haveI : (volume : Measure (Fin n → E4)).IsAddHaarMeasure := Measure.pi.isAddHaarMeasure _
  have c := contDiffOn_convolution_right_with_param (𝕜 := ℝ) (μ := (volume : Measure (Fin n → E4))) (n := ⊤) (f := fun _ : Fin n → E4 => (1 : ℂ))
    (ContinuousLinearMap.mul ℝ ℂ) (g := fun (p : E) (t : Fin n → E4) => h p (-t)) (s := O) (k := -Q) oO cQ.neg
    (fun p x hp hx => z p hp _ (by simpa using hx)) (locallyIntegrable_const _)
    (sm.comp (contDiff_fst.prodMk contDiff_snd.neg).contDiffOn fun p hp => ⟨hp.1, trivial⟩)
  refine (c.comp (contDiff_id.prodMk contDiff_const).contDiffOn fun p hp => (⟨hp, trivial⟩ : (p, (0 : Fin n → E4)) ∈ O ×ˢ univ)).congr fun p _ => ?_
  simp [MeasureTheory.convolution_def]

example : ParamSmooth := paramSmooth

end Recon
