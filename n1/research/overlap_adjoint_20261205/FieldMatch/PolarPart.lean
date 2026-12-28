import PolarReadings

/-!
# A spatial finite part from tested remainders on a band

The spatial product and the time-ordered product can have different
remainders. There is no auxiliary weighted space for the unvaried word.
No differentiability or norm convergence of that word is used.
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

def polar_words (W : ∀ i, DescendantWord C φ l (components z) i)
    (faith : band_separation C l) (i : Fin 2) := (W i).word faith

theorem average_part (j : BandTest H) :
    fp.value (fun t => polar_test C l j (polar_average W t)) =
      polar_test C l j (meanComponent fp (polar_words W faith) (components (bar z))) := by
  let f := polar_test C l j
  let U := polar_words W faith
  have e := fp.sum Finset.univ (fun i t => components (bar z) i • f ((U i).localSum () t))
    (fun i => components (bar z) i • f ((U i).part fp ()))
    (fun i => ((U i).local_value fp f ()).smul (components (bar z) i))
  simpa only [meanComponent,map_sum,map_smul,polar_average,AngularWord.localSum,
    U,f,polar_words,DescendantWord.word] using fp.scalar e

def spatial_error (W : ∀ i, DescendantWord C φ l (components z) i) (w : Momentum)
    (d : ℝ) (f : ℝ → Op H) : Prop :=
  ∀ p : Op H →L[ℂ] ℂ, Tendsto (fun t => p (f t - C.full (l (polar_series W t w)) d))
    atTop (𝓝 0)

theorem norm_spatial_error {w : Momentum} {d : ℝ} {f : ℝ → Op H}
    (h : Tendsto (fun t => f t - C.full (l (polar_series W t w)) d) atTop (𝓝 0)) :
    spatial_error W w d f := by
  intro p
  simpa only [Function.comp_def,map_zero] using p.continuous.continuousAt.tendsto.comp h

theorem spatial_part (h : ordered_error W) (m : finite_modes D W)
    {w : Momentum} (hw : ‖w‖ = 1) {d : ℝ} (hd : 0 ≤ d) {f : ℝ → Op H}
    (s : spatial_error W w d f)
    (U : AngularWord (band_tests C l faith) A)
    (test : ∀ x j, U.test x j = read_U C φ D z x j) :
    fp.HasValue f
      (C.full (l (meanComponent fp (polar_words W faith) (components (bar z)) +
        U.part fp (D.ev w))) d) := by
  intro p
  let j := BandTest.both hd p
  have a := (s p).add (polar_direction_limit W h m j hw)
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

#print axioms XuGap.EnergyUnits.average_part
#print axioms XuGap.EnergyUnits.norm_spatial_error
#print axioms XuGap.EnergyUnits.spatial_part
end EnergyUnits
end XuGap
