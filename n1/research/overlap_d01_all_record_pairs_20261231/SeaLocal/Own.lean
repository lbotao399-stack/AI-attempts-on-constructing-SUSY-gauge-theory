import SeaLocal.SizeLaw

/-! Each mass may instead use its own divisor. Account for both numerator drift and the change of scale. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaLocal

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
variable (r : FixedRegulator) (j k : Slot r.geometry.n)
variable {x y e : ℝ} (hy : 0 < y) (hu : y ≤ 1) (budget : Budget r y e)
  (hx : 0 ≤ x) (h : x ≤ y/2)

theorem native_value (q : Spectator (bare r)) (m : ℝ) :
    normalized r j k m q =
      score r (readRow (bare r) j) (pairedFamily (bare r) (readRow (bare r) k)) q m := rfl

theorem divisor_change {x t : ℝ} (hx : 0 ≤ x) (h : x ≤ t) (hu : t ≤ 1)
    (q : Spectator (bare r)) :
    ‖normalized r j k t q - normalized r j k x q‖ ≤
    ‖response r j k t q - response r j k x q‖ / SeaZero.volume r 0 +
      (SeaZero.volume r t / SeaZero.volume r x - 1) * ‖normalized r j k t q‖ := by
  have a := vol_positive r hx (h.trans hu)
  have b := vol_positive r (hx.trans h) hu
  have d : 0 ≤ SeaZero.volume r t / SeaZero.volume r x - 1 :=
    sub_nonneg.mpr ((one_le_div a).mpr (volume_order r hx h hu))
  have e : normalized r j k t q - normalized r j k x q =
      (response r j k t q - response r j k x q) / (SeaZero.volume r x : ℂ) -
      ((SeaZero.volume r t / SeaZero.volume r x - 1 : ℝ):ℂ) * normalized r j k t q := by
    have p := Complex.ofReal_ne_zero.mpr a.ne'
    have w := Complex.ofReal_ne_zero.mpr b.ne'
    rw [Complex.ofReal_sub,Complex.ofReal_div,Complex.ofReal_one]
    unfold normalized
    field_simp
    ring
  rw [e]
  apply (norm_sub_le _ _).trans
  rw [norm_div,norm_mul,Complex.norm_real,Complex.norm_real,
    Real.norm_of_nonneg a.le,Real.norm_of_nonneg d]
  exact add_le_add (div_le_div_of_nonneg_left (norm_nonneg _) (volume_pos r)
    (volume_order r le_rfl hx (h.trans hu))) le_rfl

include hy hu budget hx h in
theorem own_change {q : Spectator (bare r)} (hq : Measurable q) (bq : ∀ z, ‖q z‖ ≤ 1) :
    ‖normalized r j k (y/2) q - normalized r j k x q‖ ≤
    e / (2*(r.geometry.n:ℝ)^2*y) + e * Real.sqrt (e / (3/2 * (r.geometry.n:ℝ)^4 * y^2)) := by
  have a : y/2 < y := by linarith
  have p : 0 < y/2 := by positivity
  apply (divisor_change r j k hx h (a.le.trans hu) q).trans
  have g := bounded_change r j k hy hu budget hx h hq bq
  rw [common_difference] at g
  have d := SeaRatio.charge r hu budget hx h a.le
  have w := probe_bill r j k p a hu budget bq
  rw [half_scale] at w
  have n : 0 ≤ e := le_trans (sub_nonneg.mpr
    ((one_le_div (vol_positive r hx (h.trans (a.le.trans hu)))).mpr
      (volume_order r hx h (a.le.trans hu)))) d
  exact add_le_add g (mul_le_mul d w (norm_nonneg _) n)

#print axioms XuGap.SeaLocal.native_value
#print axioms XuGap.SeaLocal.divisor_change
#print axioms XuGap.SeaLocal.own_change

end XuGap.SeaLocal
