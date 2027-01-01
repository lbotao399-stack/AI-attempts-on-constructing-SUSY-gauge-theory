import SeaIsotropy.Result

/-! Uniform control of the individual unscaled two-slot readings, including strictly zero mass. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaChiral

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
open SeaZero
open SeaRatio
open SeaMoment
open SeaLocal
open SeaIsotropy
variable (r : FixedRegulator) (f k : Row r.geometry.n) (U : r.gaugeConfig)
variable {t x y c : ℝ} (ht : 0 < t) (hu : t ≤ 1)

include ht hu

theorem positive_size (hc : c ∈ spectrumRows U) (hx : 0 < x) (h : x ≤ t) :
    ‖value r f k U x c‖ ≤
      density r t U * speed U t (dual f) c * component U (dual k) c := by
  rw [value_eq,norm_mul,Complex.norm_real,Real.norm_of_nonneg (gauge_density_nonnegative _ _)]
  by_cases e : gaugeDensity r.beta U = 0
  · simp [density,e]
  have p := ActualU2ChargeOrientation.actual_pointwise_massive_positive r.geometry r.beta U e
  apply le_trans (mul_le_mul_of_nonneg_left
    (block_transfer (show Active r.beta U x from ⟨e,hx,h.trans hu⟩)
      (show Active r.beta U t from ⟨e,ht,hu⟩) h
      (p x hx (h.trans hu)).le (p t ht hu).le f k hc) (gauge_density_nonnegative _ _))
  unfold density
  exact le_of_eq (by ring)

theorem size_squared (hc : c ∈ spectrumRows U) (hx : x ∈ Set.Icc 0 t) :
    ‖value r f k U x c‖ ^ 2 ≤
      (density r t U * component U (dual k) c ^ 2) *
        (density r t U * speed U t (dual f) c ^ 2) := by
  have a : ‖value r f k U x c‖ ≤
      density r t U * speed U t (dual f) c * component U (dual k) c := by
    rcases hx.1.eq_or_lt with h|h
    · subst x
      apply le_of_tendsto (((value_cont r f k U c).norm.tendsto 0).comp grid_limit)
      filter_upwards [grid_limit.eventually (gt_mem_nhds ht)] with i hi
      exact positive_size r f k U ht hu hc (grid_pos i) (le_of_lt hi)
    exact positive_size r f k U ht hu hc h hx.2
  exact (pow_le_pow_left₀ (norm_nonneg _) a 2).trans (le_of_eq (by ring))

#print axioms XuGap.SeaChiral.positive_size
#print axioms XuGap.SeaChiral.size_squared

end XuGap.SeaChiral
