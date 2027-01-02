import WickJets.Scalar
import Mathlib.Analysis.Calculus.SmoothSeries

/-! Differentiate a complete path class before evaluating its row. All derivative orders use one summable unsigned path envelope. -/
namespace XuGap.WickJets
noncomputable section
open scoped BigOperators

open scoped ContDiff
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : ℕ} {x : E} {A B P Q : ℝ}

theorem sum_rates {I : Type} (p : I → ℝ) (s : Summable p) (f : I → E → ℂ)
    (h : ∀ i z, priced K z A (p i) (f i)) (x : E) :
    priced K x A (∑' i, p i) (fun z => ∑' i, f i z) := by
  let v := fun m : ℕ => fun i => A^m * p i
  have sm (m : ℕ) (_ : (m : ℕ∞) ≤ K) : Summable (v m) := s.mul_left _
  have cost (k : ℕ) i z (hk : (k : ℕ∞) ≤ K) :
      ‖iteratedFDeriv ℝ k (f i) z‖ ≤ v k i := (h i z).2 k (ENat.coe_le_coe.mp hk)
  have d (i) : ContDiff ℝ ((K : ℕ∞) : WithTop ℕ∞) (f i) := (h i x).1
  refine ⟨contDiff_tsum d sm cost,fun m hm => ?_⟩
  have hk := ENat.coe_le_coe.mpr hm
  rw [iteratedFDeriv_tsum_apply d sm cost hk,← tsum_mul_left]
  have b := fun i => cost m i x hk
  have t := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) b (sm m hk)
  exact (norm_tsum_le_tsum_norm t).trans (Summable.tsum_le_tsum b t (sm m hk))

end
end XuGap.WickJets
#print axioms XuGap.WickJets.sum_rates
