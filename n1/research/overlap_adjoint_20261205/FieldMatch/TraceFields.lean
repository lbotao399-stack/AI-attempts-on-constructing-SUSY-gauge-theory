import TraceDiagonal

/-!
# The spacelike component from smooth angular tests

Only the positive hemisphere enters the integrated estimate. At
the equator we insert the original radial product from the sector.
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

variable (W : ∀ i, DescendantWord C φ l (components z) i) (faith : band_separation C l)
    (fp : FinitePart)


def upper_matrix (W : ∀ i, DescendantWord C φ l (components z) i)
    (x : H) (d t : ℝ) (u : Momentum) : ℂ :=
  if 0 < u 0 then ⟪x,polar_residual W d t u x⟫_ℂ else 0

def spatial_trace (W : ∀ i, DescendantWord C φ l (components z) i)
    (w : Momentum) (d : ℝ) (f : ℝ → Op H) : Prop :=
  ∀ x : J.resolution.smooth, angular_integral_power (upper_matrix W x d) ∧
    angular_disk (upper_matrix W x d) w
      (fun t => ⟪(x:H),(f t - C.full (l (polar_series W t w)) d) x⟫_ℂ)

theorem trace_spatial_error (s : Sector J.resolution.smooth)
    {w : Momentum} (hw : ‖w‖ = 1) {d : ℝ} {f : ℝ → Op H}
    (a : finite_terms f) (h : spatial_trace W w d f) : spatial_error W w d f := by
  apply norm_spatial_error
  apply diagonal_limit s (a.sub (finite_polar W d w))
  intro x
  exact disk_trace hw (h x).1 (h x).2

theorem tested_spatial_part (h : tested_order W) (m : finite_modes D W)
    {w : Momentum} (hw : ‖w‖ = 1) {d : ℝ} (hd : 0 ≤ d) {f : ℝ → Op H}
    (s : spatial_error W w d f)
    (U : AngularWord (band_tests C l faith) A)
    (test : ∀ x j, U.test x j = read_U C φ D z x j) :
    fp.HasValue f
      (C.full (l (meanComponent fp (polar_words W faith) (components (bar z)) +
        U.part fp (D.ev w))) d) := by
  intro p
  let j := BandTest.both hd p
  have a := (s p).add (tested_direction_limit W h m j hw)
  rw [add_zero] at a
  let u : ℝ → ℂ := fun t => polar_test C l j (polar_average W t)
  have k : Tendsto ((fun t => p (f t)) - (u + U.test (D.ev w) j)) atTop (𝓝 0) := by
    apply a.congr'
    filter_upwards with t
    rw [map_sub,Pi.sub_apply,Pi.add_apply,test]
    change p (f t) - p (C.full (l (polar_series W t w)) d) +
      (p (C.full (l (polar_series W t w)) d) - (u t + read_U C φ D z (D.ev w) j t)) = _
    abel
  have e := fp.limit k
  rw [map_sub,map_add,sub_eq_zero,AngularWord.test_part] at e
  rw [e,show fp.value u = _ from average_part W faith fp j]
  have b (v : Y) : (band_tests C l faith).eval j v = p (C.full (l v) d) :=
    both_eval C l hd p v
  rw [b,map_add,map_add,Pi.add_apply,map_add]
  rfl

#print axioms XuGap.EnergyUnits.trace_spatial_error
#print axioms XuGap.EnergyUnits.tested_spatial_part
end EnergyUnits
end XuGap
