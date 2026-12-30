import XuGap.WardResolventSea
import XuGap.WardResolventDifferentiate

/-!
# Every fixed Borel event has a true partition response
-/

noncomputable section
open MeasureTheory Set
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open XuGap.WardGram
namespace XuGap.WardResolvent

variable {n : ℕ} [NeZero n] (β m t : ℝ) {s : Set (Config n)}

def node (s : Set (Config n)) :=
  localMass β m t ((linkMeasure n).restrict s)

theorem event_integral (e : Even n) (ht : 0 < t) (hs : MeasurableSet s)
    (f : Config n → ℝ) :
    (∫ U in s, density β m 1 t U * f U ∂linkMeasure n) =
      comparison β m 1 t n * (∫ U in s, f U ∂shifted β m t n) := by
  rw [← integral_indicator hs, ← integral_indicator hs, ← sea_integral _ _ _ e ht]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun U => ?_
  by_cases h : U ∈ s <;> simp [h]

theorem event_value (e : Even n) (ht : 0 < t) (hs : MeasurableSet s) :
    node β m t s 0 =
      comparison β m 1 t n * (shifted β m t n).real s := by
  simpa only [node, localMass, scale_zero, mul_one,setIntegral_const, smul_eq_mul]
    using event_integral β m t e ht hs (fun _ => 1)

theorem event_deriv (e : Even n) (ht : 0 < t) (hs : MeasurableSet s) :
    HasDerivAt (node β m t s)
      (comparison β m 1 t n *
        (∫ U in s, reading m 1 t U ∂shifted β m t n)) 0 := by
  letI := links_probability n
  rw [← event_integral β m t e ht hs]
  simpa only [scale_zero,speed,node] using
    differentiate β m t ((linkMeasure n).restrict s) ht 0

#print axioms XuGap.WardResolvent.node
#print axioms XuGap.WardResolvent.event_integral
#print axioms XuGap.WardResolvent.event_value
#print axioms XuGap.WardResolvent.event_deriv

end XuGap.WardResolvent
