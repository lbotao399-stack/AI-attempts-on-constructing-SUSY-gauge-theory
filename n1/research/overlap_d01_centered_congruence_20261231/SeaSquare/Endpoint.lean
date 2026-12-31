import SeaSquare.Spare
import SeaSquare.Basis

/-! At zero the value is fixed by the original exterior word, even when no individual pairing has a limit. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaSquare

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
open SeaWidths hiding expansion
open SeaGeometry
open SeaZero
open SeaRatio
open SeaMoment
open SeaLocal
open SeaIsotropy
open SeaChiral
open SeaMeasured
open SeaFour
open OriginalMeasure.Occupied (fieldKet field_read blade)
open SeaRoster
variable {d : ℕ} (r : FixedRegulator) (U : r.gaugeConfig)
variable {t D b : ℝ} (ht : 0 < t) (hu : t ≤ 1)
variable (f : Fin (2*d) → Row r.geometry.n) (p : Profile U (2*d))
variable (a : gaugeDensity r.beta U ≠ 0) (fit : Fits p)
include a fit in
theorem positive {m : ℝ} (h : 0 < m) (q : m ≤ 1) :
    packet f p m = (spare p m:ℂ) * rays f p m :=
  interior_ray ⟨a,h,q⟩ f p fit
    (ActualU2ChargeOrientation.actual_pointwise_massive_positive r.geometry r.beta U a m h q).le

include a fit in
theorem endpoint :
    packet f p 0 = (spare p 0:ℂ) * rays f p 0 := by
  have z := ((packet_cont f p).tendsto 0).comp grid_limit
  have h := (((Complex.continuous_ofReal.comp (spare_cont p)).mul
    (rays_cont a d f p)).tendsto 0).comp grid_limit
  exact tendsto_nhds_unique (z.congr' (Eventually.of_forall fun i =>
    positive r U f p a fit (grid_pos i) (grid_le i))) h

include a in
theorem packet_limit :
    Tendsto (fun i => vacuum U (grid i) *
      expansion (kernelEntry (grid i)) d f p) atTop (𝓝 (packet f p 0)) := by
  refine (((packet_cont f p).tendsto 0).comp grid_limit).congr' ?_
  exact Eventually.of_forall (fun i => packet_eq ⟨a,grid_pos i,grid_le i⟩ f p)

include a in
theorem uncovered_zero {j : Slot r.geometry.n} (w : j ∈ free p)
    (e : energyEigen U j = 0) : packet f p 0 = 0 := by
  by_cases h : Fits p
  · rw [endpoint r U f p a h,missed a p w e,Complex.ofReal_zero,zero_mul]
  exact overfull _ _ h _

#print axioms XuGap.SeaSquare.positive
#print axioms XuGap.SeaSquare.endpoint
#print axioms XuGap.SeaSquare.packet_limit
#print axioms XuGap.SeaSquare.uncovered_zero

end XuGap.SeaSquare
