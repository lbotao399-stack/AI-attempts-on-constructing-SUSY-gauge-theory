import SeaIsotropy.Original

/-! Reach zero by continuity of undivided atoms. The two ordered masses may be picked in either order. -/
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

include ht hu

theorem density_nn : 0 ≤ density r t U := by
  rw [← tuned_density r ht hu]
  exact sea_nonneg _ (tuned_rho r t ht hu) U

theorem ordered_chord (hx : 0 ≤ x) (h : x ≤ y) (hy : y ≤ t)
    (hc : c ∈ spectrumRows U) :
    ‖value r f k U y c - value r f k U x c‖^2 ≤
    ((density r t U - density r 0 U) * component U (dual k) c ^ 2) *
      (density r t U * speed U t (dual f) c ^ 2) := by
  rcases hx.eq_or_lt with e|e
  · subst x
    rcases h.eq_or_lt with d|d
    · subst y
      rw [sub_self,norm_zero,zero_pow (by decide : 2 ≠ 0)]
      exact mul_nonneg
        (mul_nonneg (sub_nonneg.mpr (baseline r U ht hu)) (sq_nonneg _))
        (mul_nonneg (density_nn r U ht hu) (sq_nonneg _))
    have a : Continuous (fun m => ‖value r f k U y c - value r f k U m c‖^2) :=
      (continuous_const.sub (value_cont r f k U c)).norm.pow 2
    apply le_of_tendsto ((a.tendsto 0).comp grid_limit)
    filter_upwards [grid_limit.eventually (gt_mem_nhds d)] with i hi
    exact positive_chord r f k U ht hu (grid_pos i) (le_of_lt hi) hy hc
  exact positive_chord r f k U ht hu e h hy hc

theorem closed_chord (hx : x ∈ Set.Icc 0 t) (hy : y ∈ Set.Icc 0 t)
    (hc : c ∈ spectrumRows U) :
    ‖value r f k U y c - value r f k U x c‖^2 ≤
    ((density r t U - density r 0 U) * component U (dual k) c ^ 2) *
      (density r t U * speed U t (dual f) c ^ 2) := by
  rcases le_total x y with d|d
  · exact ordered_chord r f k U ht hu hx.1 d hy.2 hc
  rw [norm_sub_rev]
  exact ordered_chord r f k U ht hu hy.1 d hx.2 hc

#print axioms XuGap.SeaIsotropy.density_nn
#print axioms XuGap.SeaIsotropy.ordered_chord
#print axioms XuGap.SeaIsotropy.closed_chord

end XuGap.SeaIsotropy
