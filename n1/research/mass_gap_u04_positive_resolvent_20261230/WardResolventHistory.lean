import XuGap.WardResolventSplit
import XuGap.WardResolventMean
import XuGap.WardResolventDeficit

/-!
# History estimates on the original gauge variable

Each set in the tree can inspect all links. The hierarchy uses
only that the partition at a fixed node is measurable, disjoint
and complete there. No probabilities of zero cells are divided out.
-/

noncomputable section
open MeasureTheory Set
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
namespace XuGap.WardResolvent

variable {n : ℕ} [NeZero n] (β m t : ℝ)

def budget (s : Set (Config n)) (v : ℝ) :=
  price (shifted β m t n) (reading m 1 t) (1+t^2) s v

def loss (s r : Set (Config n)) :=
  (1+t^2) * deriv (fun x => Real.log
    ((shifted β m (scale t x) n).real r / (shifted β m (scale t x) n).real s)) 0

theorem loss_eq (e : Even n) (ht : 0 < t) {s r : Set (Config n)}
    (hs : MeasurableSet s) (hr : MeasurableSet r)
    (hp : 0 < (shifted β m t n).real s) (hq : 0 < (shifted β m t n).real r) :
    loss β m t s r = step (shifted β m t n) (reading m 1 t) (1+t^2) s r := by
  rw [loss,(branch_deriv β m t e ht hs hr hp hq).deriv,step]

theorem read_price_integrable (e : Even n) (ht : 0 < t) :
    Integrable (fun U => Real.exp (-((1+t^2)*reading m 1 t U))) (shifted β m t n) := by
  letI := shifted_probability β m t e ht
  exact (continuous_const.mul (reading_cont _ _ _ ht)).neg.rexp.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

theorem leaf (e : Even n) (ht : 0 < t) {s : Set (Config n)} (hs : MeasurableSet s)
    {v : ℝ} (h : ∀ U ∈ s, (1+t^2) *
      (average (shifted β m t n) (reading m 1 t) s - reading m 1 t U) ≤ v) :
    budget β m t s v := by
  letI := shifted_probability β m t e ht
  exact price_of_floor _ _ _ hs (read_price_integrable β m t e ht) h

theorem root (e : Even n) (ht : 0 < t) {v : ℝ}
    (h : budget (n := n) β m t univ v) : deficit β m t n ≤ Real.exp v := by
  letI := shifted_probability β m t e ht
  have hu : (shifted β m t n).real univ = 1 := by simp [Measure.real]
  rw [budget,price,average,Measure.restrict_univ,hu,div_one,one_mul] at h
  have d : deficit β m t n = Real.exp ((1+t^2)*center β m 1 t n) *
      ∫ U, Real.exp (-((1+t^2)*reading m 1 t U)) ∂shifted β m t n := by
    rw [deficit,← integral_const_mul]
    apply integral_congr_ae
    refine Filter.Eventually.of_forall fun U => ?_
    dsimp only
    rw [mul_sub, sub_eq_add_neg, Real.exp_add]
  rw [d]
  refine (mul_le_mul_of_nonneg_left h (Real.exp_pos _).le).trans_eq ?_
  rw [← Real.exp_add,center,add_sub_cancel]

#print axioms XuGap.WardResolvent.budget
#print axioms XuGap.WardResolvent.loss
#print axioms XuGap.WardResolvent.loss_eq
#print axioms XuGap.WardResolvent.read_price_integrable
#print axioms XuGap.WardResolvent.leaf
#print axioms XuGap.WardResolvent.root

end XuGap.WardResolvent
