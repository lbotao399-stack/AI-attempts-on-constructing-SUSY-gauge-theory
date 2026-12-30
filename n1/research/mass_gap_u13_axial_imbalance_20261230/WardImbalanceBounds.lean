import XuGap.WardImbalanceExponents
import XuGap.WardImbalanceQuartet

/-!
# Four one-sided estimates at fixed geometric mean
-/

noncomputable section
open scoped Matrix BigOperators
open MeasureTheory
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open XuGap.ActualU1SourceWellDefinedU01 XuGap.Measured.Sea XuGap.WardDefect
namespace XuGap.WardImbalance

variable (r : XuGap.ActualU1FiniteRegulator) (m : ℝ)

def realBounds (A B u E : ℝ) :=
  ∀ t : ℝ, t = goldStep ∨ t = -goldStep →
    response r m t ≤ Real.exp (u*quadratic A B t+E) ∧
    response r m (-2*t) ≤ Real.exp (u*quadratic A B (-2*t)+E)

variable (hm : 0 < m)
include hm

theorem product_upper {A B u E : ℝ} (hr : realBounds r m A B u E)
    {t : ℝ} (ht : t = goldStep ∨ t = -goldStep) :
    productAt r m t ≤ Real.exp (4*u*(A+B)+4*E) := by
  have hb : balanced t := by
    rcases ht with rfl|rfl
    · exact balanced_goldStep
    · exact balanced_neg balanced_goldStep
  exact real_pair_bound hb (response_nn r m hm t) (response_nn r m hm (-2*t))
    (hr t ht).1 (hr t ht).2

theorem quartet_exp {A B u E : ℝ} (hr : realBounds r m A B u E) :
    quartet r m goldStep ≤ Real.exp (4*u*(A+B)+4*E) := by
  have hf := product_upper r m hm hr (Or.inl rfl)
  have hb := product_upper r m hm hr (Or.inr rfl)
  unfold quartet
  linarith only [hf,hb]

#print axioms XuGap.WardImbalance.realBounds
#print axioms XuGap.WardImbalance.product_upper
#print axioms XuGap.WardImbalance.quartet_exp

end XuGap.WardImbalance
