import SeaMeasured.Choice
import SeaMeasured.Rates

/-! An energy budget plus one counting check suffices for the original, uncentered reading. -/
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
variable (r : FixedRegulator) {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
variable (U : Ω → r.gaugeConfig) {ι : Type*} (I : Finset ι)
variable (F : Ω → ι → Row r.geometry.n)
variable (law : MeasurePreserving U μ (linkMeasure r.geometry.n))
variable {t D R H P K η τ a : ℝ}
variable (ht : 0 < t) (hu : t ≤ 1)
variable (hi : Integrable (effort r U I F t) μ)
    (h : (∫ z, effort r U I F t z ∂μ) ≤ H * SeaZero.volume r t)
include law ht hu hi h

theorem allowance (hp : t ≤ η) (hh : η ≤ 1)
    (hd : 0 ≤ D) (d : D ≤ P) (k : 0 ≤ K) (src : Budget r t (K*η^2))
    (a : 0 ≤ H) (b : H ≤ P) :
    Integrable (loss r U I F t D η P) μ ∧
    (∫ z, loss r U I F t D η P z ∂μ) / SeaZero.volume r 0 ≤ (3+8*K)*P*η := by
  have he := ht.trans_le hp
  have hv := normalizer r ht hu
  obtain ⟨j,c⟩ := constant_price r μ U I F law hi h D
  obtain ⟨i,rp⟩ := integrated r μ U I F law ht hu hi h hd a he hh k d
    (by linarith only [a,b]) src
  obtain ⟨u,q⟩ := physical_extra r μ U law ht hu (G:=P) _ j
  refine ⟨i.add u,?_⟩
  unfold loss
  rw [integral_add i u,q]
  exact contact_rate (volume_pos r) hv ht.le hp hh k (hd.trans d) src
    (c.trans (mul_le_mul_of_nonneg_right (by linarith only [d,b]) hv.le)) rp

#print axioms XuGap.SeaMeasured.allowance

end XuGap.SeaMeasured
