import SeaMeasured.Shell
import SeaMeasured.Stop
import SeaMeasured.Price

/-! A local stencil pays through the signed Taylor expansion before evaluating the bare probe. -/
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
variable {a R L J P T : ℝ}
structure Layers (v : ℂ) (a t R L J T P : ℝ) (n : ℕ) : Prop where
  positive : 0 ≤ R
  period : 2 ≤ L
  nonnegative : 0 ≤ J
  growth : J^5 ≤ L^6
  small : a^9 ≤ R^5
  terminal : T^5 ≤ a^19
  factor : 0 ≤ P
  series : ∃ (f : ℕ → ℂ) (B : ℝ),
    HasSum (fun j : ℕ => f j * ((t/a:ℝ):ℂ)^(j+1)) v ∧
    HasSum (fun j : ℕ => ‖f j‖ * R^(j+1)) B ∧
    B ≤ P * (T + ∑ j ∈ Finset.range n, shell a R L J j)

theorem collect {v : ℂ} {t : ℝ} {n : ℕ} (ha : 0 < a)
    (h : Layers v a t R L J T P n) : Residual v (t/a) R (3 * P * a^2) := by
  obtain ⟨f,B,u,c,p⟩ := h.series
  refine ⟨f,B,u,c,p.trans ?_⟩
  have e := add_le_add (stopped ha h.positive h.small h.terminal)
    (shell_sum ha h.positive h.period h.nonnegative h.growth n)
  exact (mul_le_mul_of_nonneg_left e h.factor).trans (le_of_eq (by ring))

theorem stencil (r : FixedRegulator) {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (U : Ω → r.gaugeConfig) {f : Ω → Row r.geometry.n} {σ t : ℝ} {b : ℂ} {n : ℕ}
    (ht : 0 < t) (hu : t ≤ 1) (hr : t/r.spacing ≤ R) (low : 1/2 ≤ ‖b * (SeaZero.volume r t : ℂ)‖)
    (hp : ∀ᵐ w ∂μ, Weyl (dual (f w)) σ) (i : Integrable (signed r U t σ f) μ)
    (h : Layers (b * ((∫ w, signed r U t σ f w ∂μ : ℝ) : ℂ)) r.spacing t R L J T P n) :
    Price r μ U t f (r.spacing * (6*P)) := by
  have a := r.spacing_pos
  have q : Source r μ U t σ f b r.spacing R (3*P*r.spacing^2) :=
    ⟨hp,i,collect a h⟩
  have z := SeaChiral.recover r μ U t σ f ht hu a hr low q
  refine ⟨cost_integrable r μ U ht hu hp i,?_⟩
  apply le_of_mul_le_mul_left _ a
  exact z.trans (le_of_eq (by ring))

#print axioms XuGap.SeaMeasured.Layers
#print axioms XuGap.SeaMeasured.collect
#print axioms XuGap.SeaMeasured.stencil

end XuGap.SeaMeasured
