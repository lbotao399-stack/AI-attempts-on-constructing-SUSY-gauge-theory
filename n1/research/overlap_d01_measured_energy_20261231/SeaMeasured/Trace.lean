import SeaMeasured.Envelope

/-! The unit contact carries an undivided density on every stratum including zero. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaMeasured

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
open SeaChiral
variable (r : FixedRegulator) (U : r.gaugeConfig) {x y t : ℝ}
variable (hu : t ≤ 1) (n : ℕ) (q : ℕ → ℝ) (ord : Monotone q)
variable (start : 0 ≤ q 0) (stop : q n ≤ t)
def traceAt (z : ℂ) (m : ℝ) : ℂ := (density r m U : ℂ) * z

theorem density_order (hx : 0 ≤ x) (e : x ≤ y) (hy : y ≤ 1) :
    density r x U ≤ density r y U := by
  rcases hx.eq_or_lt with a|a
  · subst x
    rcases e.eq_or_lt with b|b
    · exact le_of_eq (by rw [b])
    exact baseline r U b hy
  exact field_order r a e hy U

theorem trace_size (hu : t ≤ 1) (z : ℂ) {x : ℝ} (h : x ∈ Set.Icc 0 t) :
    ‖traceAt r U z x‖ ≤ density r t U * ‖z‖ := by
  have d := density_order r U le_rfl h.1 (h.2.trans hu)
  rw [traceAt,norm_mul,Complex.norm_real,Real.norm_of_nonneg ((zero_nn r U).trans d)]
  exact mul_le_mul_of_nonneg_right (density_order r U h.1 h.2 hu) (norm_nonneg _)

include hu ord start stop in
theorem trace_var (z : ℂ) :
    length (traceAt r U z) n q ≤ (density r t U - density r 0 U)*‖z‖ := by
  apply SeaChiral.telescope 0 _ _ (fun x => density r x U) _ n q ord start stop
  intro x y a b c
  have p := density_order r U a b (c.trans hu)
  rw [traceAt,traceAt,← sub_mul,← Complex.ofReal_sub,norm_mul,Complex.norm_real,
    Real.norm_of_nonneg (sub_nonneg.mpr p)]

#print axioms XuGap.SeaMeasured.traceAt
#print axioms XuGap.SeaMeasured.density_order
#print axioms XuGap.SeaMeasured.trace_size
#print axioms XuGap.SeaMeasured.trace_var

end XuGap.SeaMeasured
