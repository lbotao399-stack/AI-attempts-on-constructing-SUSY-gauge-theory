import EquatorSpan

/-! # Actual majorants for both ordered polar rows on the upper cap -/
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

def small_upper {E : Type} [NormedAddCommGroup E] (f : ℝ → Momentum → E) : Prop :=
  ∃ r : ℝ → Momentum → ℝ, Tendsto (fun t => ∫ u, r t u ∂direction_law) atTop (𝓝 0) ∧
    ∀ᶠ t in atTop, Integrable (r t) direction_law ∧
      ∀ᵐ u ∂direction_law, 0 ≤ r t u ∧ (u ∈ upper_cap → ‖f t u‖ ≤ r t u)

theorem upper_row_small (i : Fin 2) (hd : 0 ≤ d) :
    small_upper (row_residual W i d) := by
  obtain ⟨r,h,b⟩ := (W i).wilson d hd
  have mp : MeasurePreserving spatial_reflection direction_law direction_law :=
    ⟨spatial_reflection.continuous.measurable,direction_invariant _⟩
  refine ⟨fun t u => r t (spatial_reflection u), h.congr' ?_, ?_⟩
  · filter_upwards [b] with t ht
    exact (reflected_integral (r t) ht.1.aestronglyMeasurable).symm
  filter_upwards [b] with t ht
  refine ⟨(mp.integrable_comp ht.1.aestronglyMeasurable).mpr ht.1,?_⟩
  filter_upwards [mp.quasiMeasurePreserving.ae ht.2] with u hu
  exact ⟨(norm_nonneg _).trans hu,fun _ => hu⟩

theorem upper_polar_small (hd : 0 ≤ d) :
    small_upper (polar_residual W d) := by
  obtain ⟨r,hr,a⟩ := upper_row_small W 0 hd
  obtain ⟨s,hs,b⟩ := upper_row_small W 1 hd
  let p := components (bar z) 0
  let q := components (bar z) 1
  refine ⟨fun t u => ‖p‖ * r t u + ‖q‖ * s t u, ?_, ?_⟩
  · have h := (hr.const_mul ‖p‖).add (hs.const_mul ‖q‖)
    simp only [mul_zero,add_zero] at h
    apply h.congr'
    filter_upwards [a,b] with t ha hb
    rw [integral_add (ha.1.const_mul _) (hb.1.const_mul _),
      integral_const_mul,integral_const_mul]
  filter_upwards [a,b] with t ha hb
  refine ⟨(ha.1.const_mul _).add (hb.1.const_mul _),?_⟩
  filter_upwards [ha.2,hb.2] with u hu hv
  refine ⟨add_nonneg (mul_nonneg (norm_nonneg _) hu.1) (mul_nonneg (norm_nonneg _) hv.1),?_⟩
  intro h
  rw [polar_rows W _ _ h, Fin.sum_univ_two]
  apply (norm_add_le _ _).trans
  rw [norm_smul,norm_smul]
  exact add_le_add (mul_le_mul_of_nonneg_left (hu.2 h) (norm_nonneg _))
    (mul_le_mul_of_nonneg_left (hv.2 h) (norm_nonneg _))

#print axioms XuGap.EnergyUnits.upper_row_small
#print axioms XuGap.EnergyUnits.upper_polar_small

end EnergyUnits
end XuGap
