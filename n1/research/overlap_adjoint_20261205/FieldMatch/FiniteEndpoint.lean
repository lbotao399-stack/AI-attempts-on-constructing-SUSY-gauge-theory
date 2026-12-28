import VectorNorm

/-!
# Spatial norm error from the actual radial segment and vector matrix elements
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

variable {E G : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup G]
    [NormedSpace ℂ G] [NormedSpace ℝ G] [CompleteSpace G]

theorem finite_radial (U : WilsonWord E) :
    finite_terms (fun b => ∫ t in (0:ℝ)..b, U.field t) := by
  have hR := intervalIntegral_tendsto_integral_Ioi 0 U.integrable
    (tendsto_id : Tendsto (fun t : ℝ => t) atTop atTop)
  have h := finite_terms.sum Finset.univ (fun i => finite_terms.multiple (U.O i)
    (fun b => ∫ t in (0:ℝ)..b, U.c i t))
  refine (h.add (finite_terms.limit hR)).agree ?_
  filter_upwards [eventually_ge_atTop (0:ℝ)] with b hb
  exact (U.integral_expansion hb).symm

theorem finite_reading (U : WilsonWord E) (L : E →L[ℂ] G) {f : ℝ → G}
    (h : ∀ t, 0 ≤ t → L (U.field t) = f t) :
    finite_terms (fun b => ∫ t in (0:ℝ)..b, f t) := by
  refine ((finite_radial U).map L).agree ?_
  filter_upwards [eventually_ge_atTop (0:ℝ)] with b hb
  rw [← L.intervalIntegral_comp_comm (U.field_local hb)]
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le hb] at ht
  exact h t ht.1

theorem finite_endpoint (N M : WilsonWord E) (L : E →L[ℂ] G) (p q : G →L[ℂ] G)
    {f n m : ℝ → G} {X : G}
    (hn : ∀ t, 0 ≤ t → L (N.field t) = n t)
    (hm : ∀ t, 0 ≤ t → L (M.field t) = m t)
    (integral : ∀ b, 0 ≤ b → X = f b +
      (p (∫ t in (0:ℝ)..b, n t) + q (∫ t in (0:ℝ)..b, m t))) :
    finite_terms f := by
  have a := (finite_reading N L hn).map p
  have b := (finite_reading M L hm).map q
  refine ((finite_terms.constant X).sub (a.add b)).agree ?_
  filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
  exact sub_eq_iff_eq_add.mpr (integral t ht)

theorem finite_polar (W : ∀ i, DescendantWord C φ l (components z) i)
    (d : ℝ) (w : Momentum) :
    finite_terms (fun t => C.full (l (polar_series W t w)) d) := by
  have h := finite_terms.sum Finset.univ (fun i =>
    finite_terms.sum Finset.univ (fun j =>
      finite_terms.multiple (C.full (l ((W i).v j)) d)
        (fun t => components (bar z) i * (W i).c j t (spatial_reflection w))))
  simpa only [polar_series,map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,
    Finset.smul_sum,smul_smul] using h

def matrix_error (W : ∀ i, DescendantWord C φ l (components z) i) (w : Momentum)
    (d : ℝ) (f : ℝ → Op H) : Prop :=
  vector_limit (fun t => f t - C.full (l (polar_series W t w)) d)

theorem spatial_recovery (W : ∀ i, DescendantWord C φ l (components z) i)
    {w : Momentum} {d : ℝ} {f : ℝ → Op H} (a : finite_terms f)
    (h : matrix_error W w d f) :
    Tendsto (fun t => f t - C.full (l (polar_series W t w)) d) atTop (𝓝 0) :=
  vector_norm_limit (a.sub (finite_polar W d w)) h

#print axioms XuGap.EnergyUnits.finite_radial
#print axioms XuGap.EnergyUnits.finite_reading
#print axioms XuGap.EnergyUnits.finite_endpoint
#print axioms XuGap.EnergyUnits.finite_polar
#print axioms XuGap.EnergyUnits.spatial_recovery

end EnergyUnits
end XuGap
