import Su2Construction.CenterIndex
import Su2Construction.CenterDomain

/-! Only the trace of the generator needs a continuous extension for
the integrated sign. No continuous choice of a kernel basis is assumed. -/
noncomputable section
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
open MeasureTheory Filter Topology
namespace XuGap.Su2Construction
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open ActualU1GaugeContinuityU01 ActualU1AdmittedPolarityU01 ActualU1SourceWellDefinedU01

set_option maxHeartbeats 900000
set_option maxRecDepth 4000
open OriginalMeasure

open ActualU1GaugeAdmissionU01 ActualU1WilsonFrameU01 ActualU2APShiftPower

variable {n : ℕ} [NeZero n]

def extendedAxial (U : Config n) : Op n :=
  (1/2:ℂ) • (chir - polarityExtension (wilsonH U))

theorem continuous_extendedAxial : Continuous (extendedAxial (n := n)) :=
  continuous_const.smul (continuous_const.sub (polarityExtension_continuous.comp wilsonH_continuous))

theorem extendedAxial_eq {B : Site n → Fin 4 → Fin 4 → ZMod 2} (β : ℝ) (U : Config n)
    (h : U ∈ closure {V | backgroundWeight β B V ≠ 0}) : extendedAxial U = axialQ U := by
  rw [axialQ_formula,extendedAxial,polarityExtension_eq_actual β U (background_slack B β U h)]

theorem extended_lift (η : Link n → ZMod 2) (U : Config n) :
    extendedAxial (centerLift η * U) = extendedAxial U := by
  simp only [extendedAxial,lift_wilson]

variable (r : FixedRegulator) {B : Site r.geometry.n → Fin 4 → Fin 4 → ZMod 2}
  (U : r.gaugeConfig) (ha : U ∈ closure {V | backgroundWeight r.beta B V ≠ 0})
include ha

theorem extended_index : (extendedAxial U).trace = (indexValue r U:ℂ) := by
  rw [extendedAxial_eq r.beta U ha,bg_axial_index r U ha]

theorem extended_phase :
    Complex.exp (Complex.I * ((Real.pi / 2:ℝ):ℂ) * (extendedAxial U).trace) =
      Complex.I ^ modeCount r U := by
  rw [extended_index r U ha,bg_quarter_index r U ha]

theorem local_index_constant :
    ∀ᶠ V in 𝓝[closure {W | backgroundWeight r.beta B W ≠ 0}] U, indexValue r V = indexValue r U := by
  have hc : Continuous (fun V : r.gaugeConfig =>
      ‖(extendedAxial V).trace - (extendedAxial U).trace‖) :=
    (continuous_extendedAxial.matrix_trace.sub continuous_const).norm
  have h : ∀ᶠ V in 𝓝 U, ‖(extendedAxial V).trace - (extendedAxial U).trace‖ < 1 :=
    (isOpen_lt hc continuous_const).mem_nhds (by simp)
  filter_upwards [h.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with V hv hx
  rw [extended_index r V hx,extended_index r U ha,← Int.cast_sub,Complex.norm_intCast] at hv
  have hi : |indexValue r V - indexValue r U| < (1:ℤ) := by exact_mod_cast hv
  rw [abs_lt] at hi
  omega

omit ha in
theorem phase_continuous (B : Site r.geometry.n → Fin 4 → Fin 4 → ZMod 2) (m : ℝ)
    {k : ℕ} (f : r.gaugeConfig → Fin k → r.slots → ℂ) (hf : Continuous f) :
    Continuous (fun V => (backgroundWeight r.beta B V : ℂ) * fieldWord V m k (f V) *
      Complex.I ^ modeCount r V) := by
  have hc : Continuous (fun V : r.gaugeConfig =>
      Complex.exp (Complex.I * ((Real.pi / 2:ℝ):ℂ) * (extendedAxial V).trace)) :=
    (continuous_const.mul continuous_extendedAxial.matrix_trace).cexp
  refine ((background_word_continuous B r.beta m k f hf).mul hc).congr ?_
  intro V
  by_cases h : backgroundWeight r.beta B V = 0
  · simp [h]
  rw [extended_phase r (B := B) V (subset_closure h)]

end XuGap.Su2Construction
end
