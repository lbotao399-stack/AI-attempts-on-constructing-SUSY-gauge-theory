import SeaFour.Response
import SeaFour.Sharp

/-! A paid retained perturbation of the literal four-slot word at the microscopic probe. -/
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
variable (law : MeasurePreserving U μ (linkMeasure r.geometry.n))
variable {τ K w δ : ℝ}
variable (top : probeMass r τ ≤ 1) (src : Budget r (probeMass r τ) (costAt K w τ))
variable (hk : 0 ≤ K) (hw : w ≤ Real.exp (-2*τ)) (hp : 0 ≤ P) (hd : 0 ≤ δ)
variable (σ : ι → ℝ) (κ' : κ → ℝ) {X Y : ℝ} {s : ι → ℝ} {u : κ → ℝ} {b e : ℂ}
variable (p : Inputs r μ U I σ F (probe r τ) r.spacing X s b)
variable (j : Inputs r μ U J κ' H (probe r τ) r.spacing Y u e)

include law top src hk hw hp hd p j in
theorem replacement (mesh : r.spacing ≤ 1)
    (m : ∀ z, massSq r I (F z) ≤ r.spacing*P)
    (n : ∀ z, massSq r J (H z) ≤ r.spacing*P)
    (q : (∑ l ∈ I, s l) ≤ δ^2*P) (z : (∑ l ∈ J, u l) ≤ P) :
    PaidFour r μ U I J F H (probe r τ) (r.spacing*P)
      (5*(δ+r.spacing)*P^2 * (1+2*K*Real.exp (-τ)^2)) := by
  have ha := r.spacing_pos
  exact apply_at_probe r μ U I J F H top src hk hw (by positivity)
    (defect_pairs r μ U I J F H law hp m n σ κ' p j mesh z hd q) n

#print axioms XuGap.SeaFour.replacement

end XuGap.SeaFour
