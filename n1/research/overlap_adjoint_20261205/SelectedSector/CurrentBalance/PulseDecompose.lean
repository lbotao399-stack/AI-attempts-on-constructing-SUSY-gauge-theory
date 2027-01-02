import SelectedSector.OuterPulse
import SelectedSector.SpatialError

/-! Separate the local flux calculation from the two spatial errors. The test is exactly the same at every time in the reflected word. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped BigOperators ComplexConjugate
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000

variable {h B m : ℝ} {f g : ℝ → ℝ}

theorem reflectedPulse_one (h m : ℝ) :
    reflectedPulse h (fun _ => m) = m := by
  have t (x) : pulseAt h (fun _ => m) x = m := by
    rw [pulseAt_eq]
    simp [Function.iterate_succ_apply',fwdDiff]
  unfold reflectedPulse
  rw [show pulseAt h (fun _ => m) = fun _ => m from funext t,t]

theorem reflectedPulse_sub (h : ℝ) (f g : ℝ → ℝ) :
    reflectedPulse h (fun t => f t - g t) = reflectedPulse h f - reflectedPulse h g := by
  unfold reflectedPulse
  rw [show pulseAt h (fun t => f t - g t) = fun y => pulseAt h f y - pulseAt h g y
       from funext (pulseAt_sub f g),pulseAt_sub]

theorem reflectedPulse_close (hh : 0 ≤ h)
    (p : ∀ t ∈ Icc h (8*h), |f t - g t - m| ≤ B) :
    |reflectedPulse h f - reflectedPulse h g - m| ≤ 225*B := by
  have v := reflectedPulse_price (f:=fun t => f t - g t - m) hh p
  rwa [reflectedPulse_sub,reflectedPulse_sub,reflectedPulse_one] at v

variable {E : Type*} [MeasurableSpace E] {μ : Measure E}

theorem pulse_decompose {ζ χ v : E → ℝ}
    (f : Integrable (fun z => ζ z * v z) μ)
    (g : Integrable (fun z => ζ z * (χ z - 1) * v z) μ)
    (a : Integrable (fun z => χ z * ((1-ζ z) * v z)) μ) :
    (∫ z, χ z * v z ∂μ) - (∫ z, χ z * ((1-ζ z)*v z) ∂μ) =
      (∫ z, ζ z * (χ z - 1) * v z ∂μ) + ∫ z, ζ z * v z ∂μ := by
  rw [sub_eq_iff_eq_add,←integral_add g f,←integral_add (f:=fun z => ζ z * (χ z-1) * v z + ζ z * v z) (g.add f) a]
  exact integral_congr_ae (Eventually.of_forall fun z => by ring)

#print axioms XuGap.SelectedSector.reflectedPulse_one
#print axioms XuGap.SelectedSector.reflectedPulse_sub
#print axioms XuGap.SelectedSector.reflectedPulse_close
#print axioms XuGap.SelectedSector.pulse_decompose
end XuGap.SelectedSector
