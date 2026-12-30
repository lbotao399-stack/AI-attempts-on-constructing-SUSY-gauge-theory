import SeaZero.Prices

/-! The massless ordered height response is represented by a positive law with a regulator-independent interior floor. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaZero

set_option maxHeartbeats 1400000
set_option maxRecDepth 4300

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
  ActualU1BlockShiftU01 SeaRows SeaRoots
  ActualD01NativeInverse ActualD01SpectralProjection ActualU1PolaritySpectralU01 ActualU2GWAlgebra
open SeaSpectator SeaRecords SeaFrames SeaFloor
open ActualU2GaugeMass ActualD01SpectralCharge ActualU2SpinReality ActualU2AdmittedSkew
open SeaHopping
open SeaTranslations
open SeaFilter
open SeaWidths SeaGeometry
variable (r : FixedRegulator)

theorem integral_limit {v : ℝ → ℂ} (hv : Measurable v) (bv : ∀ c, ‖v c‖ ≤ 1) :
    Tendsto (fun j => ∫ c, v c ∂law (stage r j)) atTop (𝓝 (∫ c, v c ∂endpoint r)) := by
  rw [endpoint_integral r hv bv]
  exact law_quadrature r hv bv

theorem endpoint_read (x : Site r.geometry.n) (i l : Fin 4) (a : Fin 3)
    {v : ℝ → ℂ} (hv : Measurable v) (bv : ∀ c, ‖v c‖ ≤ 1) :
    -(coefficient (s:=bare r) x i l * hit (bare r) x i l a v) = ∫ c, v c ∂endpoint r :=
  tendsto_nhds_unique (hit_limit r x i l a hv bv) (integral_limit r hv bv)

theorem event_limit {E : Set ℝ} (he : MeasurableSet E) :
    Tendsto (fun j => (law (stage r j)).real E) atTop (𝓝 ((endpoint r).real E)) := by
  have t := integral_limit r (select_meas he) (select_bdd E)
  simp_rw [SeaFilter.select,indicator_value _ he] at t
  exact (Complex.continuous_re.tendsto _).comp t

theorem endpoint_support :
    ∀ᵐ c ∂endpoint r, c ∈ Set.Ioo (0:ℝ) 1 := by
  haveI := endpoint_finite r
  rw [ae_iff]
  change endpoint r (Set.Ioo (0:ℝ) 1)ᶜ = 0
  have h := event_limit r (E := (Set.Ioo (0:ℝ) 1)ᶜ) measurableSet_Ioo.compl
  have t (j : ℕ) : (law (stage r j)).real (Set.Ioo (0:ℝ) 1)ᶜ = 0 := by
    rw [Measure.real, show law (stage r j) (Set.Ioo (0:ℝ) 1)ᶜ = 0 from
      ae_iff.mp (height_support (stage_rho r j)),ENNReal.toReal_zero]
  simp_rw [t] at h
  exact (ENNReal.toReal_eq_zero_iff _).mp
    (tendsto_nhds_unique h tendsto_const_nhds) |>.resolve_right (measure_ne_top _ _)

theorem endpoint_middle :
    retained r.geometry.n / 8 ≤ (endpoint r).real middle :=
  ge_of_tendsto' (event_limit r middle_meas) fun j => middle_mass (stage_rho r j)

def strength : ℝ := (endpoint r).real Set.univ

theorem strength_limit : Tendsto (fun j => amplitude (stage r j)) atTop (𝓝 (strength r)) := by
  have t := event_limit r MeasurableSet.univ
  simp_rw [fun j => height_total (stage_rho r j)] at t
  exact t

theorem strength_lower : SeaHopping.rate r.geometry.n / 8 ≤ strength r :=
  ge_of_tendsto' (strength_limit r) fun j => uniform_amplitude (stage_rho r j)

theorem strength_positive : 0 < strength r :=
  lt_of_lt_of_le (div_pos (rate_pos _) (by norm_num)) (strength_lower r)

#print axioms XuGap.SeaZero.integral_limit
#print axioms XuGap.SeaZero.endpoint_read
#print axioms XuGap.SeaZero.event_limit
#print axioms XuGap.SeaZero.endpoint_support
#print axioms XuGap.SeaZero.endpoint_middle
#print axioms XuGap.SeaZero.strength
#print axioms XuGap.SeaZero.strength_limit
#print axioms XuGap.SeaZero.strength_lower
#print axioms XuGap.SeaZero.strength_positive

end XuGap.SeaZero
