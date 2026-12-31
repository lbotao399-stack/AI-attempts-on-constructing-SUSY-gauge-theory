import SeaMeasured.Integral
import SeaMeasured.Envelope

/-! The comparison uses the mass at the time of each reading in the divisor. -/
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

theorem adjusted_price (D : ℝ) (hp : 0 < η) :
    Integrable (adjusted r U I F t 1 D η) μ ∧
    (∫ z, adjusted r U I F t 1 D η z ∂μ) ≤
       (D/η + D/2 + H/2) * (SeaZero.volume r t - SeaZero.volume r 0) +
         2*η * (H/2) * SeaZero.volume r t := by
  obtain ⟨s,hs⟩ := change_price r μ U I F law hi h D hp
  obtain ⟨c,hc⟩ := constant_price r μ U I F law hi h D
  have q := (fraction_range r le_rfl ht.le hu).1
  refine ⟨s.add (c.const_mul _),?_⟩
  unfold adjusted
  rw [integral_add s (c.const_mul _),integral_const_mul]
  apply (add_le_add hs (mul_le_mul_of_nonneg_left hc q)).trans
  apply le_of_eq
  rw [increment]
  field_simp [(normalizer r ht hu).ne']
  ring

theorem integrated (hd : 0 ≤ D) (hh : 0 ≤ H) (hp : 0 < η) (he : η ≤ 1)
    (k : 0 ≤ K) (d : D ≤ P) (b : H/2 ≤ P) (src : Budget r t (K*η^2)) :
    Integrable (adjusted r U I F t 1 D η) μ ∧
    (∫ z, adjusted r U I F t 1 D η z ∂μ) / SeaZero.volume r 0 ≤ (2+5*K)*P*η := by
  obtain ⟨i,q⟩ := adjusted_price r μ U I F law ht hu hi h D hp
  exact ⟨i,(div_le_iff₀ (volume_pos r)).2 (q.trans
    (SeaChiral.remainder (volume_pos r) hp he k hd (by positivity) d b src))⟩

#print axioms XuGap.SeaMeasured.adjusted_price
#print axioms XuGap.SeaMeasured.integrated

end XuGap.SeaMeasured
