import PolarDirection

/-!
# Restricting the finite Euclidean coefficients

Only the angular dependence of the finitely many local coefficients
is prescribed. Integrating determines the constant term. The same
arc weights recover the nonconstant term at every unit direction.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
namespace EnergyUnits
open Compose UniformGradient
open Continuum (PointFamily Motion Generators Sector Charges)

set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 5500

variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {L ι : Type} [Group L] [TopologicalSpace L] {J : JointSpectrum H}
    {Z₀ : ContinuumSector J L ι} {F : PointMultiplet Z₀.fields.susy V τ}
    {φ : V} {C : MultipletChart Z₀ F}
    {Y : Type} [AddCommGroup Y] [Module ℂ Y] {l : Y →ₗ[ℂ] V}
    {A : Type} [NormedAddCommGroup A] [InnerProductSpace ℂ A] [FiniteDimensional ℂ A]
    {D : SphereModes A} {z : Z} {R : SpinSlots 1 5 →ₗ[ℂ] V}

theorem mode_average (D : SphereModes A) {c : Momentum → ℂ}
    (hi : Integrable c direction_law) (b : ℂ) (u : A →ₗ[ℂ] ℂ)
    (h : ∀ w : Momentum, ‖w‖ = 1 → c (spatial_reflection w) = b + u (D.ev w)) :
    (∫ w, c w ∂direction_law) = b := by
  letI := direction_prob
  letI := FiniteDimensional.complete ℂ A
  let f := u.toContinuousLinearMap
  rw [← reflected_integral c hi.aestronglyMeasurable]
  have e : (fun w => c (spatial_reflection w)) =ᵐ[direction_law]
      fun w => b + f (D.ev w) := direction_support.mono fun w hw => h w hw.1
  rw [integral_congr_ae e, integral_add (integrable_const _) (f.integrable_comp D.integrable),
    f.integral_comp_comm D.integrable,D.zero,map_zero,add_zero]
  simp

def finite_modes (D : SphereModes A) (W : ∀ i, DescendantWord C φ l (components z) i) :=
  ∀ᶠ t in atTop, ∀ i k, ∃ (b : ℂ) (u : A →ₗ[ℂ] ℂ),
    ∀ w : Momentum, ‖w‖ = 1 →
      (W i).c k t (spatial_reflection w) = b + u (D.ev w)

variable (W : ∀ i, DescendantWord C φ l (components z) i)

theorem polar_affine (h : finite_modes D W) :
    ∀ᶠ t in atTop, ∃ u : A →ₗ[ℂ] Y, ∀ w : Momentum, ‖w‖ = 1 →
      polar_series W t w = polar_average W t + u (D.ev w) := by
  have c : ∀ᶠ t in atTop, ∀ i k, Integrable ((W i).c k t) direction_law :=
    eventually_all.mpr fun i => (W i).coeff
  filter_upwards [h,c] with t ht hc
  choose b r hr using ht
  have e (i k) : (W i).mean k t = b i k :=
    mode_average D (hc i k) _ _ (hr i k)
  refine ⟨∑ i, components (bar z) i • ∑ k, (r i k).smulRight ((W i).v k),?_⟩
  intro w hw
  simp only [polar_series,polar_average,fun i k => hr i k w hw,e,
    LinearMap.sum_apply,LinearMap.smul_apply,LinearMap.smulRight_apply,add_smul,
    Finset.sum_add_distrib,smul_add]

def polar_difference (W : ∀ i, DescendantWord C φ l (components z) i)
    (t : ℝ) (a : SphereArc) := polar_series W t (a.w 1) - polar_series W t (a.w 0)

theorem polar_recovery (h : finite_modes D W) :
    ∀ᶠ t in atTop, ∀ w : Momentum, ‖w‖ = 1 →
      polar_series W t w = polar_average W t + D.sample (polar_difference W t) (D.ev w) := by
  filter_upwards [polar_affine W h] with t ht
  obtain ⟨u,hu⟩ := ht
  intro w hw
  have e : polar_difference W t = fun a => u (D.ev (a.w 1)) - u (D.ev (a.w 0)) := by
    funext a
    rw [polar_difference,hu _ (a.unit 1 (right_mem_Icc.mpr zero_le_one)),
      hu _ (a.unit 0 (left_mem_Icc.mpr zero_le_one)),add_sub_add_left_eq_sub]
  rw [hu w hw,e,D.sample_linear]

#print axioms XuGap.EnergyUnits.mode_average
#print axioms XuGap.EnergyUnits.polar_affine
#print axioms XuGap.EnergyUnits.polar_recovery
end EnergyUnits
end XuGap
