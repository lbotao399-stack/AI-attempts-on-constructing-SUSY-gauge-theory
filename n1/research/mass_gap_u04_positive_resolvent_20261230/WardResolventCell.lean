import XuGap.WardResolventJensen
import XuGap.WardResolventBins

/-!
# Two directions for the branch test on one event
-/

noncomputable section
open MeasureTheory Set
open XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.WardResolvent

variable {n : ℕ} [NeZero n] (β m t : ℝ) {s : Set (Config n)}

def term (s : Set (Config n)) :=
  (shifted β m t n).real s * Real.exp (-loss β m t univ s)

def share (s : Set (Config n)) :=
  Real.exp ((1+t^2)*center β m 1 t n) *
    ∫ U in s, Real.exp (-((1+t^2)*reading m 1 t U)) ∂shifted β m t n

theorem term_eq (e : Even n) (ht : 0 < t) (hs : MeasurableSet s) :
    term β m t s = Real.exp ((1+t^2)*center β m 1 t n) *
      ((shifted β m t n).real s * Real.exp (-((1+t^2) *
        average (shifted β m t n) (reading m 1 t) s))) := by
  letI := shifted_probability β m t e ht
  have hu : (shifted β m t n).real univ = 1 := by simp [Measure.real]
  rw [term]
  rcases eq_or_lt_of_le (show 0 ≤ (shifted β m t n).real s from measureReal_nonneg) with h | h
  · rw [← h,zero_mul,zero_mul,mul_zero]
  have hp : 0 < (shifted β m t n).real univ := by rw [hu];exact zero_lt_one
  have hm : average (shifted β m t n) (reading m 1 t) univ = center β m 1 t n := by
    rw [average,hu,Measure.restrict_univ,div_one,center]
  rw [loss_eq β m t e ht MeasurableSet.univ hs hp h,step,hm,
    mul_left_comm (Real.exp _),← Real.exp_add]
  congr 2
  ring

theorem term_le (e : Even n) (ht : 0 < t) (hs : MeasurableSet s) :
    term β m t s ≤ share β m t s := by
  letI := shifted_probability β m t e ht
  rw [term_eq _ _ _ e ht hs,share]
  exact mul_le_mul_of_nonneg_left (cell_jensen _ _ _ (integrable_read _ _ _ _ e ht)
    (read_price_integrable _ _ _ e ht) _) (Real.exp_pos _).le

theorem share_le (e : Even n) (ht : 0 < t) (hs : MeasurableSet s) {v : ℝ}
    (hv : budget β m t s v) : share β m t s ≤ Real.exp v * term β m t s := by
  rw [term_eq _ _ _ e ht hs,share,mul_left_comm (Real.exp v)]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  rw [budget,price,sub_eq_add_neg,Real.exp_add] at hv
  rw [mul_left_comm (Real.exp v)]
  exact hv

#print axioms XuGap.WardResolvent.term
#print axioms XuGap.WardResolvent.share
#print axioms XuGap.WardResolvent.term_eq
#print axioms XuGap.WardResolvent.term_le
#print axioms XuGap.WardResolvent.share_le

end XuGap.WardResolvent
