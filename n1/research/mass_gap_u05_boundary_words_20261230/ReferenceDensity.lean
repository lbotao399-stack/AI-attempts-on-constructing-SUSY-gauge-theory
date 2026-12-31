import BoundaryWords.RelativeFactor
import ThermalWords.Tally

/-! The actual positive-mass sea gives the reference integral. Positivity is used only where the gauge density does not vanish. -/
noncomputable section
namespace BoundaryWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function MeasureTheory
open XuGap.ActualFiniteSU2OverlapU01
open LatticeGap hiding Good
open LatticeDag.Ordered LatticeDag.Exchange LatticeDag.Compact
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
variable {n : ℕ} [NeZero n] {P Q : Config n → Obs n} {B C : ℝ}
open XuGap.ActualU2GaugeMass XuGap.ActualU1GaugeContinuityU01
open TwistedVacuum PairedWords
open ThermalWords
open XuGap.ActualU1AdjointAlgebraU01 XuGap.ActualU1WilsonFrameU01
open XuGap.ActualU1BlockShiftU01 XuGap.ActualU1GaugeAdmissionU01
open XuGap.ActualMicroscopicRowsU01 LatticeDag.Periodic
variable {a μ : Fin 4} {x y : Site n} {d k : ℕ} {U V : Config n}
variable {u β s t : ℝ}
open scoped Classical ComplexOrder
open XuGap.ActualU1SourceWellDefinedU01
variable {m β' : ℝ}

open XuGap.ActualU2VacuumSign

def seaDensity (β m : ℝ) (U : Config n) : ℝ := gaugeDensity β U * ‖vacuum U m‖

theorem sea_pos (β m : ℝ) (U : Config n) : 0 ≤ seaDensity β m U :=
  mul_nonneg (gauge_density_nonnegative β U) (norm_nonneg _)

theorem sea_cont (n : ℕ) [NeZero n] (β m : ℝ) :
    Continuous (seaDensity (n:=n) β m) := by
  refine (LatticeDag.Compact.berezin_continuous β m (1 : Obs n)).norm.congr fun U => ?_
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (gauge_density_nonnegative β U),
    berezin_one]
  rfl

theorem sea_integrable (n : ℕ) [NeZero n] (β m : ℝ) :
    Integrable (seaDensity (n:=n) β m) (linkMeasure n) := by
  letI : IsFiniteMeasure (linkMeasure n) := by unfold linkMeasure; infer_instance
  exact (sea_cont n β m).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem sea_val (he : Even n) (p : 0 < m) (b : m ≤ 1) (β : ℝ) (U : Config n) :
    (seaDensity β m U : ℂ) = gaugeDensity β U * vacuum U m := by
  by_cases h : gaugeDensity β U = 0
  · simp [seaDensity,h]
  have e := vacuum_massive_positive_of_orientation β U h m p b
    (by rw [XuGap.OriginalMeasure.charge_orientation he]; norm_num)
  have f : vacuum U m = ((vacuum U m).re:ℂ) := by
    exact Complex.ext (by simp) (by simp [vacuum_im_zero β U h m])
  rw [seaDensity,Complex.ofReal_mul]
  congr 1
  rw [f,Complex.norm_real,Real.norm_eq_abs,abs_of_pos e]

theorem sea_integral (he : Even n) (p : 0 < m) (b : m ≤ 1) (β : ℝ) :
    ∫ U, seaDensity β m U ∂linkMeasure n = ‖denominator (n:=n) β m‖ := by
  have t : denominator (n:=n) β m =
      ((∫ U, seaDensity β m U ∂linkMeasure n : ℝ):ℂ) := by
    rw [denominator,← integral_complex_ofReal]
    exact integral_congr_ae (Eventually.of_forall (fun U => (sea_val he p b β U).symm))
  rw [t,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg]
  exact integral_nonneg (sea_pos β m)

#print axioms BoundaryWords.seaDensity
#print axioms BoundaryWords.sea_pos
#print axioms BoundaryWords.sea_cont
#print axioms BoundaryWords.sea_integrable
#print axioms BoundaryWords.sea_val
#print axioms BoundaryWords.sea_integral

end BoundaryWords
end
