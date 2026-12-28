import ConeProbes

/-! # The measured polar subtraction on the spatial boundary -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
namespace EnergyUnits

set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 5200

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S : JointSpectrum H} {Ω : H}
    {R : ℝ → ℝ → H →L[ℂ] H} {Q : ℝ → Set (H →L[ℂ] H)}
    {C A p c δ B N : ℝ} {m b n : ℕ}


open Compose UniformGradient
open Continuum (PointFamily Motion Generators Sector Charges)
variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {L ι : Type} [Group L] [TopologicalSpace L] {J : JointSpectrum H}
    {Z₀ : ContinuumSector J L ι} {F : PointMultiplet Z₀.fields.susy V τ}
    {φ : V} {C₀ : MultipletChart Z₀ F}
    {Y : Type} [AddCommGroup Y] [Module ℂ Y] {l : Y →ₗ[ℂ] V}
    {A₀ : Type} [NormedAddCommGroup A₀] [InnerProductSpace ℂ A₀] [FiniteDimensional ℂ A₀]
    {D : SphereModes A₀} {z : Z} {w : Momentum} {d e : ℝ}
    (W : ∀ i, DescendantWord C₀ φ l (components z) i)

set_option maxHeartbeats 400000
open Metric

theorem cap_product_continuous (C₀ : MultipletChart Z₀ F) (φ : V) (z : Z)
    (hd : 0 ≤ d) (t : ℝ) : ContinuousOn (cap_product C₀ φ z d t) upper_cap := by
  intro u hu
  have h : 0 < (ordered_coordinates t u).1 := by
    rw [ordered_components]
    exact mul_pos (Real.exp_pos _) hu.2
  exact ((mixed_differential C₀ φ (components (bar z)) hd h).continuousAt.comp
    (ordered_coordinates t).continuous.continuousAt).continuousWithinAt

def equator_jets (C₀ : MultipletChart Z₀ F) (φ : V) (z : Z)
    (w : Momentum) (d : ℝ) (f : ℝ → Op H) : Prop :=
  ∀ x : J.resolution.smooth, ∃ e : ℝ, d ≤ e ∧
    cone_probes (cap_product C₀ φ z e) f w
      ((innerSL ℂ (x:H)).comp (ContinuousLinearMap.apply ℂ H (x:H))) (equator_eval J x d)

theorem jets_spatial_error (s : Sector J.resolution.smooth)
    (m : finite_modes D W) (hd : 0 ≤ d) (hw : ‖w‖ = 1) (h₀ : w 0 = 0)
    {f : ℝ → Op H} (a : finite_terms f)
    (h : equator_jets C₀ φ z w d f) : spatial_error W w d f := by
  apply norm_spatial_error
  apply diagonal_limit s (a.sub (finite_polar W d w))
  intro x
  obtain ⟨e,he,hx⟩ := h x
  obtain ⟨v,hv⟩ := capSeries_exists W m e
  have p : small_upper (fun t u => cap_product C₀ φ z e t u - capSeries W D e (v t) u) := by
    apply small_upper_congr (upper_polar_small W (hd.trans he))
    filter_upwards [hv] with t ht
    intro u hu
    rw [ht u hu.1]
    rfl
  have k := cone_probe_limit hw h₀ (cap_product_continuous C₀ φ z (hd.trans he))
    hx (capSeries W D e) (capSeries_regular W D e) v p a
  apply k.congr'
  filter_upwards [hv] with t ht
  rw [ht _ hw,equator_nested C₀ _ he,ContinuousLinearMap.sub_apply,inner_sub_right]
  rfl

#print axioms XuGap.EnergyUnits.cap_product_continuous
#print axioms XuGap.EnergyUnits.jets_spatial_error

end EnergyUnits
end XuGap
