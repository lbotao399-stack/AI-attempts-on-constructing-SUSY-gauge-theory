import PairedWords.Range
import TwistedVacuum.Cone

/-! Eliminate diagonal contributions with independent samples, and cancel the odd part. -/
noncomputable section
namespace PairedWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open TwistedVacuum MeasureTheory
variable {X : Type} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
variable {K : X → X → ℝ}

theorem measured_positive (h : Tested K) (k : Tame (Function.uncurry K)) :
    0 ≤ total μ K := by
  have hd := k.pull (measurable_id.prodMk measurable_id)
  have hr (x : X) := k.pull ((measurable_const (a := x)).prodMk measurable_id)
  exact total_nonneg h.swap (hd.integrable μ) (fun x => (hr x).integrable μ)
    (k.integrable (μ.prod μ)).integral_prod_left (fun _ u => h.pos u)

theorem measured_cancel (h : ∀ x y, K y x = -K x y) (k : Tame (Function.uncurry K)) :
    total μ K = 0 := by
  have eq : total μ K = -total μ K := by
    unfold total row
    conv_lhs =>
      rw [integral_integral_swap (k.integrable (μ.prod μ))]
      arg 2
      ext x
      arg 2
      ext y
      rw [h x y]
    simp_rw [integral_neg]
  linarith

#print axioms PairedWords.measured_positive
#print axioms PairedWords.measured_cancel

end PairedWords
end
