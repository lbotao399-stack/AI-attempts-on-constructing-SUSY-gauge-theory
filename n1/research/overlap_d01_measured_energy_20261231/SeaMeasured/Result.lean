import SeaMeasured.Allowance
import SeaMeasured.Torus

/-! Measured two-slot comparison on the original source through zero, with the unit contact. -/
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
variable (T : ι → ℝ) {w : ℝ}
include law in
theorem actual (top : probeMass r τ ≤ 1) (src : Budget r (probeMass r τ) (costAt K w τ))
    (hk : 0 ≤ K) (hw : w ≤ Real.exp (-2*τ)) (hp : 0 ≤ τ) (mesh : r.spacing ≤ 1)
    (h : ∀ i ∈ I, Price r μ U (probe r τ) (fun z => F z i) (r.spacing*T i))
    (q : (∑ i ∈ I, T i) ≤ P) (hd : 0 ≤ D) (d : D ≤ P)
    (g : ∀ z, massSq r I (F z) ≤ r.spacing*P) :
    ∃ B : Ω → ℝ, Integrable B μ ∧
      (∫ z, B z ∂μ) / SeaZero.volume r 0 ≤ (3+16*K)*(r.spacing*P)*Real.exp (-τ) ∧
      ∀ z, 0 ≤ B z ∧ actualMax r U I F (probe r τ) (r.spacing*D) z ≤ ENNReal.ofReal (B z) := by
  obtain ⟨x,l⟩ := probe_between r τ
  have c := l.le.trans top
  have a := r.spacing_pos.le
  have e : probe r τ ≤ Real.exp (-τ) := by
    apply l.le.trans
    exact mul_le_of_le_one_left (Real.exp_pos _).le (pow_le_one₀ a mesh)
  obtain ⟨i,p⟩ := effort_price r μ U I F T h a q (normalizer r x c).le
  have s := exponential_budget hk hw
    (show Budget r (probe r τ) (costAt K w τ) from (volume_order r x.le l.le top).trans src)
  have v := mul_le_mul_of_nonneg_left d a
  have z := mul_nonneg a hd
  obtain ⟨j,b⟩ := allowance r μ U I F law x c i p e
    (Real.exp_le_one_iff.mpr (by linarith)) z v (by positivity) s (z.trans v) le_rfl
  rw [show 3 + 8 * (2*K) = 3 + 16*K by ring] at b
  exact ⟨_,j,b,fun u => choice r U I F x c z (Real.exp_pos (-τ)) u
    (by linarith only [g u,v])⟩

#print axioms XuGap.SeaMeasured.actual

end XuGap.SeaMeasured
