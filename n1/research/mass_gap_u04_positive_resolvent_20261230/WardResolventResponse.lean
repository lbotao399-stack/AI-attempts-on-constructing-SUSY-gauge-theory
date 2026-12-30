import XuGap.WardResolventEvent

/-!
# The response of every conditional branch probability

A log derivative is only used on nodes of positive probability.
The event itself stays fixed when the probing mass varies.
-/

noncomputable section
open MeasureTheory
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open XuGap.WardGram
namespace XuGap.WardResolvent

def average {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (f : Ω → ℝ) (s : Set Ω) :=
  (∫ a in s, f a ∂μ) / μ.real s

variable {n : ℕ} [NeZero n] (β m t : ℝ) {s r : Set (Config n)}

theorem log_node (e : Even n) (ht : 0 < t) (hs : MeasurableSet s)
    (hp : 0 < (shifted β m t n).real s) :
    HasDerivAt (fun x => Real.log (node β m t s x))
      (average (shifted β m t n) (reading m 1 t) s) 0 := by
  have h := shift_pos β m t e ht
  have hu : 0 < node β m t s 0 := by rw [event_value β m t e ht hs]; exact mul_pos h hp
  have hd := (event_deriv β m t e ht hs).log hu.ne'
  rw [event_value β m t e ht hs, mul_div_mul_left _ _ h.ne'] at hd
  exact hd

theorem node_scale (e : Even n) (ht : 0 < t) (hs : MeasurableSet s) (x : ℝ) :
    node β m t s x = comparison β m 1 (scale t x) n *
      (shifted β m (scale t x) n).real s := by
  simpa only [node,localMass,scale_zero] using
    event_value β m _ e (scale_pos ht x) hs

theorem branch_deriv (e : Even n) (ht : 0 < t)
    (hr : MeasurableSet r) (hs : MeasurableSet s)
    (hp : 0 < (shifted β m t n).real r) (hq : 0 < (shifted β m t n).real s) :
    HasDerivAt (fun x => Real.log ((shifted β m (scale t x) n).real s /
      (shifted β m (scale t x) n).real r))
      (average (shifted β m t n) (reading m 1 t) s -
        average (shifted β m t n) (reading m 1 t) r) 0 := by
  have up : 0 < node β m t s 0 := by
    rw [event_value β m t e ht hs]; exact mul_pos (shift_pos _ _ _ e ht) hq
  have vp : 0 < node β m t r 0 := by
    rw [event_value β m t e ht hr]; exact mul_pos (shift_pos _ _ _ e ht) hp
  have h := (log_node β m t e ht hs hq).sub (log_node β m t e ht hr hp)
  apply h.congr_of_eventuallyEq
  filter_upwards [((event_deriv β m t e ht hs).continuousAt.eventually_ne up.ne'),
    ((event_deriv β m t e ht hr).continuousAt.eventually_ne vp.ne')] with x h₁ h₂
  rw [← Real.log_div h₁ h₂, node_scale _ _ _ e ht hs x, node_scale _ _ _ e ht hr x,
    mul_div_mul_left _ _ (shift_pos β m _ e (scale_pos ht x)).ne']

#print axioms XuGap.WardResolvent.average
#print axioms XuGap.WardResolvent.log_node
#print axioms XuGap.WardResolvent.node_scale
#print axioms XuGap.WardResolvent.branch_deriv

end XuGap.WardResolvent
