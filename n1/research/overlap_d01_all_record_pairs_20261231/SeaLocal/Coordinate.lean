import SeaLocal.Columns

/-! Return to the original gauge measure. Equal prices are used after integration only. -/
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
variable (r : FixedRegulator) {t : ℝ} (ht : 0 < t) (hu : t ≤ 1)

def rowEnergy (r : FixedRegulator) (t : ℝ) (j : Slot r.geometry.n) (U : r.gaugeConfig) : ℝ :=
  density r t U * work U t (dual (unitRow j))

def ledger (r : FixedRegulator) (t : ℝ) (j : Slot r.geometry.n) : ℝ :=
  ∫ U, rowEnergy r t j U ∂linkMeasure r.geometry.n

include ht hu

theorem power_density (j : Slot r.geometry.n) :
    (fun U => sea (tuned r t ht hu) U *
      power U (tuned r t ht hu).mass (readRow (tuned r t ht hu) j U)) =
    fun U => t * rowEnergy r t j U := by
  funext U
  rw [tuned_density,mass_eq,readRow,rowEnergy]
  by_cases e : gaugeDensity r.beta U = 0
  · simp [density,e]
  rw [from_power (show Active r.beta U t from ⟨e,ht,hu⟩)]
  ring

theorem row_integrable (j : Slot r.geometry.n) :
    Integrable (rowEnergy r t j) (linkMeasure r.geometry.n) := by
  have a := power_integrable (tuned_rho r t ht hu) (f:=readRow (tuned r t ht hu) j)
    continuous_const
  rw [power_density] at a
  simpa only [← mul_assoc,inv_mul_cancel₀ ht.ne',one_mul] using a.const_mul t⁻¹

theorem price_ledger (j : Slot r.geometry.n) :
    budget (tuned r t ht hu) (readRow (tuned r t ht hu) j) =
    t * ledger r t j / SeaZero.volume r t := by
  rw [budget,bracket,power_density,tuned_volume,ledger]
  exact congrArg (fun z : ℝ => z / SeaZero.volume r t)
    (integral_const_mul (μ:=linkMeasure r.geometry.n) t (rowEnergy r t j))

theorem row_identical (j k : Slot r.geometry.n) : ledger r t j = ledger r t k := by
  have e := common_price (tuned_rho r t ht hu) j k
  rw [price_ledger,price_ledger,div_left_inj' (normalizer r ht hu).ne'] at e
  exact mul_left_cancel₀ ht.ne' e

#print axioms XuGap.SeaLocal.rowEnergy
#print axioms XuGap.SeaLocal.ledger
#print axioms XuGap.SeaLocal.power_density
#print axioms XuGap.SeaLocal.row_integrable
#print axioms XuGap.SeaLocal.price_ledger
#print axioms XuGap.SeaLocal.row_identical

end XuGap.SeaLocal
