import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.Tactic
/-! A literal choice of the outer cutoff of original §11.4: wider
than the broad chart. The original same smooth chi produces rho,
which equals one on the entire broad support. The radial vector
extension is smooth by its squared coordinate norm, even at zero. -/
namespace Step17Source.Occupied.Marked
open scoped BigOperators
noncomputable section
def actualOldNativeOuterChartRho432(χ:ℝ→ℝ)(a s:ℝ):ℝ:=χ ((s/(2*a))^2)
theorem actualOldNativeOuterChartRhoOne432(χ:ℝ→ℝ)(a:ℝ)(ha:0<a)
    (hχ:∀x≤1,χ x=1)(s:ℝ)(hs:0≤s)(hb:s≤2*a):
    actualOldNativeOuterChartRho432 χ a s=1:=by
  have h0:0≤s/(2*a):=div_nonneg hs (by positivity)
  have h1:s/(2*a)≤1:=(div_le_one (by positivity)).mpr hb
  exact hχ _ (by nlinarith)
theorem actualOldNativeOuterChartRhoZero432(χ:ℝ→ℝ)(a:ℝ)(ha:0<a)
    (hχ:∀x,4≤x→χ x=0)(s:ℝ)(hs:4*a≤|s|):
    actualOldNativeOuterChartRho432 χ a s=0:=by
  have h2:2≤|s|/(2*a):=(le_div_iff₀ (by positivity)).mpr (by linarith)
  have he:(|s|/(2*a))^2=(s/(2*a))^2:=by rw [div_pow,div_pow,sq_abs]
  exact hχ _ (by rw [←he];nlinarith)
theorem actualOldNativeOuterChartRhoBorel432(χ:ℝ→ℝ)(a:ℝ)(hχ:Measurable χ):
    Measurable (actualOldNativeOuterChartRho432 χ a):=by
  unfold actualOldNativeOuterChartRho432
  exact hχ.comp ((measurable_id.div measurable_const).pow_const 2)
theorem actualOldNativeOuterChartRhoBound432(χ:ℝ→ℝ)(a:ℝ)(hχ:∀x,0≤χ x∧χ x≤1)(s:ℝ):
    0≤actualOldNativeOuterChartRho432 χ a s∧actualOldNativeOuterChartRho432 χ a s≤1:=hχ _
theorem actualOldNativeOuterChartRhoVectorSmooth432(χ:ℝ→ℝ)(a:ℝ)(ha:0<a)
    (hχ:ContDiff ℝ ⊤ χ):
    ContDiff ℝ ⊤ (fun v:Fin 3→ℝ=>actualOldNativeOuterChartRho432 χ a (Real.sqrt (∑c:Fin 3,(v c)^2))) :=by
  have he:(fun v:Fin 3→ℝ=>actualOldNativeOuterChartRho432 χ a (Real.sqrt (∑c:Fin 3,(v c)^2)))=
      fun v:Fin 3→ℝ=>χ ((∑c:Fin 3,(v c)^2)/(2*a)^2):=by
    funext v
    unfold actualOldNativeOuterChartRho432
    rw [div_pow,Real.sq_sqrt (Finset.sum_nonneg fun _ _=>sq_nonneg _)]
  rw [he]
  apply hχ.comp
  apply ContDiff.div_const
  apply ContDiff.sum
  intro i _
  exact ((ContinuousLinearMap.proj (R:=ℝ) i : (Fin 3→ℝ)→L[ℝ]ℝ).contDiff).pow 2
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeOuterChartRhoOne432
#print axioms Step17Source.Occupied.Marked.actualOldNativeOuterChartRhoZero432
#print axioms Step17Source.Occupied.Marked.actualOldNativeOuterChartRhoBorel432
#print axioms Step17Source.Occupied.Marked.actualOldNativeOuterChartRhoVectorSmooth432
