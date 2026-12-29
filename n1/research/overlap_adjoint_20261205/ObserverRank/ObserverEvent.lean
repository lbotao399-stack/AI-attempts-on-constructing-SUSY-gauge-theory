import ObserverTails

/-! The event concerns the original spectrum only. Every observer with
at most r outputs fails simultaneously on that event. -/

noncomputable section
open Finset Module MeasureTheory XuGap.Sprint07.Actual
open XuGap.ActualFiniteSU2OverlapU01 XuGap.PositiveHistory
open scoped Matrix
namespace XuGap.ObserverRank
set_option maxHeartbeats 1700000

theorem optimized {d h r k p : ℝ} (hd : 0 < d) (hh : 0 < h) (hr : r < k)
    (hb : ∀ u : ℝ, 0 < u → 2*u*d ≤ h + u^2 * (r + (k-r)*p)) :
    (d^2/h - r)/(k-r) ≤ p := by
  have ht := hb (h/d) (div_pos hh hd)
  have hx : d^2 ≤ h * (r+(k-r)*p) := by
    field_simp at ht
    have ht' := (le_div_iff₀ (sq_pos_of_pos hd)).mp ht
    apply le_of_mul_le_mul_left _ hh
    nlinarith
  rw [div_le_iff₀ (sub_pos.mpr hr),sub_le_iff_le_add,div_le_iff₀ hh]
  rwa [mul_comm p,add_comm,mul_comm _ h]

variable {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} [NeZero n]
  {ι : Type*} [Fintype ι]
  (U : Ω → Config n) (q τ : ℝ) (r : ℕ)

def excessRank := {ω | r < finrank ℂ (LinearMap.range (band (U ω) q τ))}

omit [MeasurableSpace Ω] in
theorem simultaneous_failure {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℂ Y]
    [FiniteDimensional ℂ Y] (B : Ω → Fine n →ₗ[ℂ] Y) (hb : finrank ℂ Y ≤ r) :
    excessRank U q τ r ⊆ {ω | ¬ HiddenGap (U ω) (B ω) q τ} := by
  intro ω hw h
  exact not_le.mpr hw ((hidden_dimension (U ω) q τ (B ω) h).trans hb)

theorem rank_mean (ν : Measure Ω) [IsProbabilityMeasure ν]
    (L : Ω → Fine n →ₗ[ℂ] EuclideanSpace ℂ ι) (x : Ω → ι → Fine n)
    (ha : MeasurableSet (excessRank U q τ r))
    (hd : Integrable (signal L x) ν) (he : Integrable (outside U q τ L x) ν)
    (hh : Integrable (cost L x) ν) {u : ℝ} (hu : 0 ≤ u) :
    2*u * ((∫ ω, signal L x ω ∂ν) - ∫ ω, outside U q τ L x ω ∂ν) ≤
      (∫ ω, cost L x ω ∂ν) +
      u^2 * ((r:ℝ) + ((Fintype.card ι:ℝ) - r) * ν.real (excessRank U q τ r)) := by
  apply mean_test ν _ _ _ _ ha hd he hh
  · intro ω hω
    have hv : finrank ℂ (LinearMap.range (band (U ω) q τ)) ≤ r := le_of_not_gt hω
    apply band_test (U ω) q τ (L ω) (x ω) hu
    exact_mod_cast (Submodule.finrank_map_le (L ω) _).trans hv
  · intro ω _
    exact unconditional_test (U ω) q τ (L ω) (x ω) hu

variable (s : ActualU1ResidualStage) (μ : Measure Ω) (links : Ω → s.reference.gaugeConfig)
  (f g : Ω → ι → s.reference.slots → ℂ) (κ δ : ℝ)

def observation (ω : Ω) := signal (fun o => tests (f o))
  (fun o => propagators (links o) s.mass (g o)) ω
def quadratic (ω : Ω) := cost (fun o => tests (f o))
  (fun o => propagators (links o) s.mass (g o)) ω
def rankEvent :=
  excessRank links ((s.reference.spacing*κ)^2) ((s.reference.spacing*δ)^2) r

omit [MeasurableSpace Ω] in
theorem observable_diagonal (ω : Ω) : observation s links f g ω =
    ∑ i, ‖rawPair (links ω) s.mass (f ω i) (g ω i)‖ := by
  simp only [observation,signal,diagonal,native_full]

omit [MeasurableSpace Ω] in
theorem observable_square (ω : Ω) : quadratic s links f g ω =
    ∑ j, ∑ i, ‖rawPair (links ω) s.mass (f ω i) (g ω j)‖^2 := by
  simp only [quadratic,cost,square,PiLp.norm_sq_eq_of_L2,native_full]

theorem probability_lower (hl : Measurable links)
    (hp : Measure.map links μ = linkMeasure s.reference.geometry.n)
    (hr : 0 < s.rho) (ha : MeasurableSet (rankEvent r s links κ δ))
    (hrk : r < Fintype.card ι)
    {d h : ℝ} (hd : 0 < d) (hh : 0 < h)
    (hi : Integrable (observation s links f g) (sea s.reference μ links s.mass))
    (hj : Integrable (quadratic s links f g) (sea s.reference μ links s.mass))
    (he : Integrable (remainder s links f g κ ((s.reference.spacing*δ)^2))
      (sea s.reference μ links s.mass))
    (hd' : d ≤ (∫ ω, observation s links f g ω ∂sea s.reference μ links s.mass) -
       ∫ ω, remainder s links f g κ ((s.reference.spacing*δ)^2) ω ∂sea s.reference μ links s.mass)
    (hh' : (∫ ω, quadratic s links f g ω ∂sea s.reference μ links s.mass) ≤ h) :
    (d^2/h-r)/((Fintype.card ι:ℝ)-r) ≤
      (sea s.reference μ links s.mass).real (rankEvent r s links κ δ) := by
  letI := stage_probability s μ links hl hp hr
  apply optimized hd hh (by exact_mod_cast hrk)
  intro u hu
  have H := rank_mean links ((s.reference.spacing*κ)^2) ((s.reference.spacing*δ)^2) r
    (sea s.reference μ links s.mass) (fun o => tests (f o))
    (fun o => propagators (links o) s.mass (g o)) ha hi he hj hu.le
  exact (mul_le_mul_of_nonneg_left hd' (by positivity : 0 ≤ 2*u)).trans
    (H.trans (add_le_add hh' le_rfl))

#print axioms XuGap.ObserverRank.optimized
#print axioms XuGap.ObserverRank.simultaneous_failure
#print axioms XuGap.ObserverRank.rank_mean
#print axioms XuGap.ObserverRank.observable_diagonal
#print axioms XuGap.ObserverRank.observable_square
#print axioms XuGap.ObserverRank.probability_lower

end XuGap.ObserverRank
