import SeaLocal.Weighted
import SeaLocal.Change
import SeaLocal.Prices

/-! The actual bare packet on the original gauge space, with two independent coordinate labels. -/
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
variable {x t y : ℝ} (ht : 0 < t) (hu : t ≤ 1)

def entry (m : ℝ) (U : r.gaugeConfig) (c : ℝ) : ℂ :=
  atom r (readRow (bare r) j) (pairedFamily (bare r) (readRow (bare r) k)) m U c

def weightedTV (x t : ℝ) (U : r.gaugeConfig) : ℝ :=
  ∑ c ∈ spectrumRows U, weight t c * ‖entry r j k x U c‖

def differenceTV (x t : ℝ) (U : r.gaugeConfig) : ℝ :=
  ∑ c ∈ spectrumRows U, ‖entry r j k t U c - entry r j k x U c‖

def both (t : ℝ) (U : r.gaugeConfig) : ℝ :=
  (rowEnergy r t j U + rowEnergy r t k U) / 2

theorem entry_eq (m : ℝ) (U : r.gaugeConfig) (c : ℝ) :
    entry r j k m U c =
    (gaugeDensity r.beta U : ℂ) * sliced U m (unitRow j) (partnerRow (unitRow k)) c := rfl

theorem both_eq (t : ℝ) (U : r.gaugeConfig) :
    both r j k t U = density r t U * pairWork U t (unitRow j) (unitRow k) := by
  unfold both rowEnergy pairWork
  ring

theorem entry_cont (U : r.gaugeConfig) (c : ℝ) :
    Continuous (fun x => entry r j k x U c) :=
  continuous_deg (atom_deg r _ _ U c)

theorem weighted_cont (t : ℝ) (U : r.gaugeConfig) :
    Continuous (fun x => weightedTV r j k x t U) :=
  continuous_finset_sum _ (fun c _ => continuous_const.mul (entry_cont r j k U c).norm)

theorem difference_cont (t : ℝ) (U : r.gaugeConfig) :
    Continuous (fun x => differenceTV r j k x t U) :=
  continuous_finset_sum _ (fun c _ => (continuous_const.sub (entry_cont r j k U c)).norm)

include ht hu
theorem both_integrable : Integrable (both r j k t) (linkMeasure r.geometry.n) :=
  ((row_integrable r ht hu j).add (row_integrable r ht hu k)).div_const 2

theorem both_exact : ∫ U, both r j k t U ∂linkMeasure r.geometry.n = ledger r t j := by
  conv_lhs => unfold both
  rw [integral_div,integral_add (row_integrable r ht hu j) (row_integrable r ht hu k)]
  change (ledger r t j + ledger r t k) / 2 = _
  rw [row_identical r ht hu k j]
  ring

#print axioms XuGap.SeaLocal.entry
#print axioms XuGap.SeaLocal.weightedTV
#print axioms XuGap.SeaLocal.differenceTV
#print axioms XuGap.SeaLocal.both
#print axioms XuGap.SeaLocal.entry_eq
#print axioms XuGap.SeaLocal.both_eq
#print axioms XuGap.SeaLocal.entry_cont
#print axioms XuGap.SeaLocal.weighted_cont
#print axioms XuGap.SeaLocal.difference_cont
#print axioms XuGap.SeaLocal.both_integrable
#print axioms XuGap.SeaLocal.both_exact

end XuGap.SeaLocal
