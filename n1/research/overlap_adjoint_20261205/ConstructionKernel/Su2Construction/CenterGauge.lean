import Su2Construction.CenterSign
import Su2Construction.Gauge

/-! Ordinary gauge transformations act on the corrected face by conjugation
and preserve the polynomial at its fixed global orientation. -/
noncomputable section
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
open MeasureTheory Filter Topology
namespace XuGap.Su2Construction
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open ActualU1GaugeContinuityU01 ActualU1AdmittedPolarityU01 ActualU1SourceWellDefinedU01

set_option maxHeartbeats 900000
set_option maxRecDepth 4000
open OriginalMeasure

open ActualU1GaugeAdmissionU01 ActualU1WilsonFrameU01 ActualU2APShiftPower

open SeaRoots

theorem center_group (b : ZMod 2) (u : SU2) : Commute (centerElement b) u := by
  show centerElement b * u = u * centerElement b
  apply Subtype.ext
  apply Subtype.ext
  exact (center_commute b (fundamental u)).eq

variable {n : ℕ} [NeZero n] (B : Site n → Fin 4 → Fin 4 → ZMod 2)

theorem center_site (η : Link n → ZMod 2) (g : Frames n) (U : Config n) :
    SeaRoots.gauge g (centerLift η * U) = centerLift η * SeaRoots.gauge g U := by
  funext l
  simp only [SeaRoots.gauge,Pi.mul_apply,centerLift]
  rw [(center_group _ _).symm.left_comm,mul_assoc]

theorem background_gauge (β : ℝ) (g : Frames n) (U : Config n) :
    backgroundWeight β B (SeaRoots.gauge g U) = backgroundWeight β B U := by
  have he (x : Site n) (μ ν : Fin 4) :
      centerElement (B x μ ν) * (g x * plaquetteGroup U x μ ν * (g x)⁻¹) =
        g x * (centerElement (B x μ ν) * plaquetteGroup U x μ ν) * (g x)⁻¹ := by
    rw [← mul_assoc,(center_group _ _).left_comm]
  simp only [backgroundWeight,corrected,← plaquette_group_matrix,← fund_mul,
    rotated_face,he,plaquetteWeight,rotated_collar,rotated_trace]

variable (r : FixedRegulator) (m : ℝ) (g : Frames r.geometry.n)
  {B : Site r.geometry.n → Fin 4 → Fin 4 → ZMod 2} {k : ℕ}

theorem bg_gauge_word (U : r.gaugeConfig) (ha : U ∈ closure {V | backgroundWeight r.beta B V ≠ 0})
    (f : Fin k → r.slots → ℂ) :
    fieldWord (SeaRoots.gauge g U) m k (fun j => f j ᵥ* star (frame g)) =
      fieldWord U m k f := by
  have h := source_congruence (majoranaMatrix U m) (star (frame g))
    (bg_skew_majorana r.beta U m ha) f
  rw [frame_transpose,← order_det,ordered_orientation r.geometry,mul_one] at h
  change orderedWord _ _ (orderedMatrix (turn g (majoranaMatrix U m))) _ = _ at h
  rw [turn_majorana] at h
  exact h

theorem bg_gauge_source (f F : r.gaugeConfig → Fin k → r.slots → ℂ)
    (c C : r.gaugeConfig → ℂ)
    (hf : ∀ U, backgroundWeight r.beta B U ≠ 0 →
      F (SeaRoots.gauge g U) = fun j => f U j ᵥ* star (frame g))
    (hc : ∀ U, backgroundWeight r.beta B U ≠ 0 → C (SeaRoots.gauge g U) = c U) :
    backgroundSource r.beta m B F C = backgroundSource r.beta m B f c := by
  unfold backgroundSource
  rw [← gauge_integral g]
  apply integral_congr_ae
  filter_upwards with U
  rw [background_gauge]
  by_cases ha : backgroundWeight r.beta B U = 0
  · simp [ha]
  rw [hc U ha,hf U ha,bg_gauge_word r m g (B := B) U (subset_closure ha)]

end XuGap.Su2Construction
end
