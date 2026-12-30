import SeaIsotropy.Chord

/-! The original gauge density and undivided polynomial of a single ordered marked pair, on an arbitrary inner interval. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaIsotropy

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
variable (r : FixedRegulator) (f k : Row r.geometry.n) (U : r.gaugeConfig)
variable {t x y c : ℝ} (ht : 0 < t) (hu : t ≤ 1)

def value (m : ℝ) (c : ℝ) :=
  atom r (fun _ => f) (pairedFamily (bare r) (fun _ => k)) m U c

theorem value_eq (m c : ℝ) :
    value r f k U m c =
    (gaugeDensity r.beta U : ℂ) * sliced U m f (partnerRow k) c := rfl

theorem value_cont (c : ℝ) : Continuous (fun m => value r f k U m c) :=
  continuous_deg (atom_deg r _ _ U c)

include ht hu in
theorem baseline : density r 0 U ≤ density r t U := by
  apply le_of_tendsto (((density_cont r U).tendsto 0).comp grid_limit)
  filter_upwards [grid_limit.eventually (gt_mem_nhds ht)] with i hi
  exact field_order r (grid_pos i) (le_of_lt hi) hu U

include ht hu in
theorem positive_chord (hx : 0 < x) (h : x ≤ y) (hy : y ≤ t)
    (hc : c ∈ spectrumRows U) :
    ‖value r f k U y c - value r f k U x c‖^2 ≤
    ((density r t U - density r 0 U) * component U (dual k) c ^ 2) *
      (density r t U * speed U t (dual f) c ^ 2) := by
  by_cases e : gaugeDensity r.beta U = 0
  · simp [value_eq,density,e]
  have g := gauge_density_nonnegative r.beta U
  have p := ActualU2ChargeOrientation.actual_pointwise_massive_positive r.geometry r.beta U e
  have d := chord (show Active r.beta U x from ⟨e,hx,h.trans (hy.trans hu)⟩)
    (show Active r.beta U y from ⟨e,hx.trans_le h,hy.trans hu⟩) h
    (p x hx (h.trans (hy.trans hu))).le (p y (hx.trans_le h) (hy.trans hu)).le
    (show Active r.beta U t from ⟨e,ht,hu⟩) hy (p t ht hu).le f k hc
  rw [value_eq,value_eq,← mul_sub,norm_mul,Complex.norm_real,Real.norm_of_nonneg g,mul_pow]
  apply le_trans (mul_le_mul_of_nonneg_left d (sq_nonneg _))
  have a : 0 ≤ density r t U := mul_nonneg g (p t ht hu).le
  have b := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (sub_le_sub_left (baseline r U hx (h.trans (hy.trans hu)))
      (density r t U)) (sq_nonneg (component U (dual k) c)))
    (mul_nonneg a (sq_nonneg (speed U t (dual f) c)))
  apply le_trans _ b
  simp only [density]
  exact le_of_eq (by ring)

#print axioms XuGap.SeaIsotropy.value
#print axioms XuGap.SeaIsotropy.value_eq
#print axioms XuGap.SeaIsotropy.value_cont
#print axioms XuGap.SeaIsotropy.baseline
#print axioms XuGap.SeaIsotropy.positive_chord

end XuGap.SeaIsotropy
