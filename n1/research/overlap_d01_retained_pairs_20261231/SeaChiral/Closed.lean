import SeaChiral.Gauge

/-! Zero mass enters by polynomial continuity, including paths which start and stay at zero. -/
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

theorem floor_cont (v : ℝ → ℂ) (h : Continuous v) (N : ℕ) (q : ℕ → ℝ) :
    Continuous (fun z : ℝ => length v N (fun i => max z (q i)) ^ 2) := by
  unfold length
  exact Continuous.pow (continuous_finset_sum _ (fun i _ =>
    ((h.comp (continuous_id.max continuous_const)).sub
      (h.comp (continuous_id.max continuous_const))).norm)) 2

include ht hu in
theorem variation_squared (hc : c ∈ spectrumRows U) (N : ℕ) (q : ℕ → ℝ)
    (ord : Monotone q) (a : 0 ≤ q 0) (b : q N ≤ t) :
    length (fun m => value r f k U m c) N q ^ 2 ≤
    4 * (((density r t U - density r 0 U) * component U (dual k) c ^ 2) *
      (density r t U * speed U t (dual f) c ^ 2)) := by
  have e : (fun i => max (0:ℝ) (q i)) = q :=
    funext fun i => max_eq_right (a.trans (ord (Nat.zero_le i)))
  have cv := (floor_cont _ (value_cont r f k U c) N q).tendsto 0
  rw [e] at cv
  apply le_of_tendsto (cv.comp grid_limit)
  filter_upwards [grid_limit.eventually (gt_mem_nhds ht)] with i hi
  exact active_path r f k U ht hu hc N (fun j => max (grid i) (q j))
    (fun _ _ h => max_le_max le_rfl (ord h)) ((grid_pos i).trans_le (le_max_left _ _))
    (max_le (le_of_lt hi) b)

#print axioms XuGap.SeaChiral.floor_cont
#print axioms XuGap.SeaChiral.variation_squared

end XuGap.SeaChiral
