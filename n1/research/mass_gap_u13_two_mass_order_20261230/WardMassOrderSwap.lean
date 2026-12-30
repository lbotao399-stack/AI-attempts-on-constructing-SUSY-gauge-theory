import XuGap.WardMassOrderCompare

/-!
# Sign and endpoint reversal preserve all ties
-/

noncomputable section
open MeasureTheory
namespace XuGap.WardMassOrder

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [SFinite μ]
  {p q f : X → ℝ} {c : ℝ}

theorem swap_cross (μ : Measure X) [SFinite μ] (p q f : X → ℝ) (c : ℝ) :
    crossing μ q p (-f) c = crossing μ p q f c := by
  rw [crossing,crossing,← integral_prod_swap]
  refine integral_congr_ae (Filter.Eventually.of_forall ?_)
  intro z
  simp only [hit_at,Pi.neg_apply,Prod.fst_swap,Prod.snd_swap]
  have he : -f z.1 ≤ -f z.2 + c ↔ f z.2 ≤ f z.1 + c := by
    constructor <;> intro hh <;> linarith only [hh]
  simp only [he]
  split <;> first | rfl | exact mul_comm _ _

#print axioms XuGap.WardMassOrder.swap_cross

end XuGap.WardMassOrder
