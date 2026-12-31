import SeaFour.Prices
import SeaFour.Join

/-! The three physical scales and an independently paid small replacement. -/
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
variable (ha : 0 < a) (hp : 0 ≤ P)
variable (T : ι → ℝ) (V : κ → ℝ)
variable (f : ∀ i ∈ I, Price r μ U t (fun z => F z i) (a*T i))
variable (h : ∀ i ∈ J, Price r μ U t (fun z => H z i) (a*V i))
variable (q : (∑ i ∈ I, T i) ≤ P) (v : (∑ i ∈ J, V i) ≤ P)
variable (m : ∀ z, massSq r I (F z) ≤ a*P) (n : ∀ z, massSq r J (H z) ≤ a*P)

include law ht hu ha hp f h q v m n in
theorem measured_pairs :
    UniformFour r μ U I J F H t (a*P) (4*a^2*P^2) := by
  have z := join_rates r μ U I J F H ht hu ha hp ha ha
    (from_prices r μ U I F law ht hu T f ha q m)
    (from_prices r μ U J H law ht hu V h ha v n)
  rwa [show (2+2)*a*a*P^2 = 4*a^2*P^2 by ring] at z

variable (σ : ι → ℝ) (τ : κ → ℝ) {X Y : ℝ} {s : ι → ℝ} {u : κ → ℝ} {b e : ℂ}
variable (p : Inputs r μ U I σ F t a X s b) (j : Inputs r μ U J τ H t a Y u e)
variable (top : a ≤ 1) (i₁ : (∑ l ∈ I, s l) ≤ P) (i₂ : (∑ l ∈ J, u l) ≤ P)

include law hp f q m n j top i₂ in
theorem mixed_pairs :
    UniformFour r μ U I J F H t (a*P) (5*a*P^2) := by
  have z := join_rates r μ U I J F H j.active j.unit j.mesh hp j.mesh one_pos
    (from_prices r μ U I F law j.active j.unit T f j.mesh q m)
    (from_retained r μ U J H law τ j hp top i₂ n)
  rwa [show (2+3)*a*1*P^2 = 5*a*P^2 by ring] at z

include law hp m n p j top i₁ i₂ in
theorem retained_pairs :
    UniformFour r μ U I J F H t (a*P) (6*P^2) := by
  have z := join_rates r μ U I J F H j.active j.unit j.mesh hp one_pos one_pos
    (from_retained r μ U I F law σ p hp top i₁ m)
    (from_retained r μ U J H law τ j hp top i₂ n)
  rwa [show (3+3)*(1:ℝ)*1*P^2 = 6*P^2 by ring] at z

include law hp m n p j top i₂ in
theorem defect_pairs {δ : ℝ} (hd : 0 ≤ δ) (qδ : (∑ l ∈ I, s l) ≤ δ^2*P) :
    UniformFour r μ U I J F H t (a*P) (5*(δ+a)*P^2) := by
  have z := join_rates r μ U I J F H j.active j.unit j.mesh hp
    (add_pos_of_nonneg_of_pos hd p.mesh) one_pos
    (defect_grant r μ U I F law σ p hp hd qδ m)
    (from_retained r μ U J H law τ j hp top i₂ n)
  rwa [show (2+3)*(δ+a)*1*P^2 = 5*(δ+a)*P^2 by ring] at z

#print axioms XuGap.SeaFour.measured_pairs
#print axioms XuGap.SeaFour.mixed_pairs
#print axioms XuGap.SeaFour.retained_pairs
#print axioms XuGap.SeaFour.defect_pairs

end XuGap.SeaFour
