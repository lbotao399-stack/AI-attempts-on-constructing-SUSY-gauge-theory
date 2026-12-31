import SeaMeasured.Pull

/-! The link marginal eliminates distinct rooted readings before taking absolute values. -/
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
variable (F : ι → Ω → Row r.geometry.n) (z : ι → ℝ)
variable {f h : Ω → Row r.geometry.n} {t y : ℝ}
variable (law : MeasurePreserving U μ (linkMeasure r.geometry.n))
variable {p q : r.gaugeConfig → Row r.geometry.n} {σ : ℝ}
variable (ht : 0 < t) (hu : t ≤ 1)
include ht hu law
theorem distinct {k l : Label r.geometry.n} (ne : k ≠ l) (rp : Rooted k p) (rq : Rooted l q)
    (hp : ∀ x, Weyl (dual (p x)) σ) (hq : ∀ x, Weyl (dual (q x)) σ)
    (cp : Continuous p) (cq : Continuous q) :
    (∫ w, word r U t σ (p ∘ U) (q ∘ U) w ∂μ) = 0 := by
  rw [(on_history r μ U law ht hu hp hq cp cq).2]
  have a := crossed (tuned_rho r t ht hu) ne rp rq
  unfold mixed at a
  have v := stage_positive _ (tuned_rho r t ht hu)
  have nz : (tuned r t ht hu).Z ≠ 0 := fun e => by rw [e,Complex.zero_re] at v;exact lt_irrefl _ v
  have e := (div_eq_zero_iff.mp a).resolve_right nz
  exact congrArg Complex.re e

#print axioms XuGap.SeaMeasured.distinct

end XuGap.SeaMeasured
