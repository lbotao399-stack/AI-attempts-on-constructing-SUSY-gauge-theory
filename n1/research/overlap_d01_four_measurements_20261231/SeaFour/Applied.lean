import SeaFour.Scales
import SeaFour.Words

/-! Apply the original partition-ratio estimate once after taking the supremum. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaFour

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
open SeaMeasured
variable (r : FixedRegulator) {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
variable (U : Ω → r.gaugeConfig) {ι κ : Type*} (I : Finset ι) (J : Finset κ)
variable (F : Ω → ι → Row r.geometry.n) (H : Ω → κ → Row r.geometry.n)
variable {t D R P Q M a : ℝ} (ht : 0 < t) (hu : t ≤ 1)
variable {w K τ : ℝ}

def PaidFour (t D P : ℝ) : Prop :=
  ∃ A : Ω → ℝ, Integrable A μ ∧ (∫ z, A z ∂μ) / SeaZero.volume r 0 ≤ P ∧
    CoversFour r U I J F H t D A ∧
    ∀ z, Words r (U z) I J (F z) (H z) t D (A z)

theorem apply_at_probe (top : probeMass r τ ≤ 1)
    (src : Budget r (probeMass r τ) (costAt K w τ)) (hk : 0 ≤ K)
    (hw : w ≤ Real.exp (-2*τ)) (hp : 0 ≤ P)
    (v : UniformFour r μ U I J F H (probe r τ) D P)
    (n : ∀ z, massSq r J (H z) ≤ D) :
    PaidFour r μ U I J F H (probe r τ) D (P*(1+2*K*Real.exp (-τ)^2)) := by
  obtain ⟨x,l⟩ := probe_between r τ
  obtain ⟨A,i,b,y⟩ := to_original r μ U I J F H top src hk hw hp v
  exact ⟨A,i,b,y,fun z =>
    words_of_cap r (U z) I J _ _ x (l.le.trans top) (y z).2.2 (n z)⟩

theorem at_measured (law : MeasurePreserving U μ (linkMeasure r.geometry.n))
    (top : probeMass r τ ≤ 1)
    (src : Budget r (probeMass r τ) (costAt K w τ)) (hk : 0 ≤ K)
    (hw : w ≤ Real.exp (-2*τ)) (hp : 0 ≤ P)
    (T : ι → ℝ) (V : κ → ℝ)
    (f : ∀ i ∈ I, Price r μ U (probe r τ) (fun z => F z i) (r.spacing*T i))
    (h : ∀ i ∈ J, Price r μ U (probe r τ) (fun z => H z i) (r.spacing*V i))
    (q : (∑ i ∈ I, T i) ≤ P) (v : (∑ i ∈ J, V i) ≤ P)
    (m : ∀ z, massSq r I (F z) ≤ r.spacing*P)
    (n : ∀ z, massSq r J (H z) ≤ r.spacing*P) :
    PaidFour r μ U I J F H (probe r τ) (r.spacing*P)
      (4*r.spacing^2*P^2 * (1+2*K*Real.exp (-τ)^2)) := by
  obtain ⟨x,l⟩ := probe_between r τ
  exact apply_at_probe r μ U I J F H top src hk hw (by positivity)
    (measured_pairs r μ U I J F H x (l.le.trans top) law r.spacing_pos hp T V f h q v m n) n

#print axioms XuGap.SeaFour.PaidFour
#print axioms XuGap.SeaFour.apply_at_probe
#print axioms XuGap.SeaFour.at_measured

end XuGap.SeaFour
