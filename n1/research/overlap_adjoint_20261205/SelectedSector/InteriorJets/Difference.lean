import InteriorJets.Binomial
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.Basic

/-! Read a contracted higher Fréchet derivative as the ordinary derivative along a line, then as a limit of positive difference quotients. -/
namespace XuGap.InteriorJets
noncomputable section
open scoped BigOperators

open Filter Topology
open scoped ContDiff
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K n : ℕ} (x : E) (v : Fin (n+1) → E)

theorem line (f : E → ℂ) (df : ContDiff ℝ K f) (hk : n < K) (t : ℝ) :
    HasDerivAt (fun s : ℝ => iteratedFDeriv ℝ n f (x + s • v 0) (Fin.tail v))
      (iteratedFDeriv ℝ (n+1) f (x + t • v 0) v) t := by
  have h : (n : WithTop ℕ∞) < K := by exact_mod_cast hk
  have a := df.differentiable_iteratedFDeriv h
  let ev := ContinuousMultilinearMap.apply ℝ (fun _ : Fin n => E) ℂ (Fin.tail v)
  have curve : HasDerivAt (fun s : ℝ => x + s • v 0) (v 0) t := by
    simpa using (((hasDerivAt_id' t).smul_const (v 0)).const_add x)
  have u := (a (x + t • v 0)).hasFDerivAt.comp_hasDerivAt t curve
  rw [iteratedFDeriv_succ_apply_left]
  exact (ev.hasFDerivAt.comp_hasDerivAt t u)

theorem limit (f : E → ℂ) (df : ContDiff ℝ K f) (hk : n < K) :
    Tendsto (fun m : ℕ => ((m:ℝ)+1) •
      (iteratedFDeriv ℝ n f (x+((m:ℝ)+1)⁻¹ • v 0) (Fin.tail v) -
       iteratedFDeriv ℝ n f x (Fin.tail v))) atTop
      (𝓝 (iteratedFDeriv ℝ (n+1) f x v)) := by
  have ht : Tendsto (fun m : ℕ => ((m:ℝ)+1)⁻¹) atTop (𝓝[≠] (0:ℝ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa only [one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    · exact Eventually.of_forall fun m => show ((m:ℝ)+1)⁻¹ ≠ 0 by positivity
  simpa only [Function.comp_def,zero_add,zero_smul,add_zero,inv_inv] using
    (line x v f df hk 0).tendsto_slope_zero.comp ht

end
end XuGap.InteriorJets
#print axioms XuGap.InteriorJets.line
#print axioms XuGap.InteriorJets.limit
