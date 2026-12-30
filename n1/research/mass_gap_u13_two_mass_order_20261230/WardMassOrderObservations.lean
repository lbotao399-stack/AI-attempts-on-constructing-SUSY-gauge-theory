import XuGap.WardMassOrderLower
import XuGap.WardMassOrderHolder
import XuGap.WardMassOrderDamped

/-!
# Three dimensionless quantities measured on the original links
-/

noncomputable section
open scoped Matrix BigOperators
open MeasureTheory
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open XuGap.ActualU1SourceWellDefinedU01 XuGap.Measured.Sea XuGap.WardDefect
namespace XuGap.WardMassOrder

variable (r : XuGap.ActualU1FiniteRegulator) {v h : ℝ}

/-- Probability of the reversed or tied order with slack c. -/
def reversal (v h c : ℝ) :=
  crossing (linkMeasure r.geometry.n) (weight r.beta (step v (-h))) (weight r.beta (step v h))
    (score v h) c / pairTotal r v h

/-- Hellinger affinity. -/
def affinity (v h : ℝ) := common r v h / Real.sqrt (pairTotal r v h)

/-- Exponential moment of the difference of the two readings. -/
def ratio (v h : ℝ) := compensated r v (-h) * compensated r v h / pairTotal r v h

def curvature (v h : ℝ) := partition r v ^ 2 / pairTotal r v h

theorem ratio_nn (hs : small v h) : 0 ≤ ratio r v h :=
  div_nonneg (mul_nonneg (comp_nn r (small_neg hs)) (comp_nn r hs)) (pair_pos r hs).le

theorem curve_pos (hs : small v h) : 0 < curvature r v h :=
  div_pos (pow_pos (part_pos r hs.1) _) (pair_pos r hs)

theorem affinity_lower (hs : small v h) {c : ℝ} (hc : 0 ≤ c) :
    affinity r v h ^ 4 / 4 ≤ reversal r v h c := by
  letI := links_probability r.geometry.n
  have he : middle (weight r.beta (step v (-h))) (weight r.beta (step v h)) =
      bridge (n := r.geometry.n) r.beta v h := by
    funext U
    rw [middle,bridge,mul_comm]
  have hmi : Integrable (middle (weight r.beta (step v (-h))) (weight r.beta (step v h)))
        (linkMeasure r.geometry.n) := by
    rw [he]
    exact on_links r (bridge_cont _ r.geometry.even _ _)
  have H := normalized_lower
    (fun U => weight_nn _ U r.geometry.even (step_range (small_neg hs)).1)
    (fun U => weight_nn _ U r.geometry.even (step_range hs).1)
    (score_cont h hs.1 (central_lt hs)).measurable hc (weight_int r _) (weight_int r _)
    hmi (pair_pos r hs) rfl
  rw [he] at H
  exact H

theorem reversal_nn (hs : small v h) (c : ℝ) : 0 ≤ reversal r v h c :=
  div_nonneg (cross_nn _ (fun U => weight_nn _ U r.geometry.even (step_range (small_neg hs)).1)
    (fun U => weight_nn _ U r.geometry.even (step_range hs).1) _ _) (pair_pos r hs).le

#print axioms XuGap.WardMassOrder.reversal
#print axioms XuGap.WardMassOrder.affinity
#print axioms XuGap.WardMassOrder.ratio
#print axioms XuGap.WardMassOrder.curvature
#print axioms XuGap.WardMassOrder.ratio_nn
#print axioms XuGap.WardMassOrder.curve_pos
#print axioms XuGap.WardMassOrder.affinity_lower
#print axioms XuGap.WardMassOrder.reversal_nn

end XuGap.WardMassOrder
