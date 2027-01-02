import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Data.Complex.Basic
noncomputable section
namespace B7ActualOldOriginalObsGauge
open Filter Set
open scoped Topology Matrix BigOperators

theorem oldGramExact432 {I:Type*}[Fintype I](v:I→ℂ):
    star v ⬝ᵥ v = ((∑ i,Complex.normSq (v i):ℝ):ℂ):=by
  rw [dotProduct,Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro i _
  exact Complex.normSq_eq_conj_mul_self.symm

theorem oldGramRealNonnegative432 {I:Type*}[Fintype I](v:I→ℂ):
    0≤(star v ⬝ᵥ v).re:=by
  rw [oldGramExact432,Complex.ofReal_re]
  exact Finset.sum_nonneg (fun _ _=>Complex.normSq_nonneg _)

theorem oldPositiveRightSlope432 (F:ℂ→ℂ)(b:ℂ)(h:HasDerivAt F b 0)
    (h0:F 0=0)(hp:∀t:ℝ,0<t→t<1→0≤(F (t:ℂ)).re):0≤b.re:=by
  have hd:HasDerivAt (fun t:ℝ=>(F (t:ℂ)).re) b.re 0:=by
    apply HasDerivAt.real_of_complex
    simpa using h
  have hl:=hd.tendsto_slope_zero_right
  have hpos:∀ᶠ t:ℝ in 𝓝[>] (0:ℝ),0<t:=self_mem_nhdsWithin
  have hlt:∀ᶠ t:ℝ in 𝓝[>] (0:ℝ),t<1:=(eventually_lt_nhds (by norm_num: (0:ℝ)<1)).filter_mono nhdsWithin_le_nhds
  have hev:=hpos.and hlt
  apply ge_of_tendsto hl
  filter_upwards [hev] with t ht
  simp only [zero_add,Complex.ofReal_zero,h0,Complex.zero_re,sub_zero,smul_eq_mul]
  exact mul_nonneg (inv_nonneg.mpr ht.1.le) (hp t ht.1 ht.2)

end B7ActualOldOriginalObsGauge
#print axioms B7ActualOldOriginalObsGauge.oldGramExact432
#print axioms B7ActualOldOriginalObsGauge.oldGramRealNonnegative432
#print axioms B7ActualOldOriginalObsGauge.oldPositiveRightSlope432
