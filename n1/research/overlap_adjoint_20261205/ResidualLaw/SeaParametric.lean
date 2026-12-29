import ResidualLaw.SeaIntegral
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! Continuity in the sea mass at every fixed regulator. The ordered
rows may also move, and need a continuous representative only on the
nonzero gauge collar. No uniform modulus is inferred here. -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped Matrix Matrix.L2OpNorm
namespace XuGap
open ActualFiniteSU2OverlapU01 ActualU1SourceWellDefinedU01 ActualU1AdmittedPolarityU01
  ActualU1GaugeContinuityU01
set_option maxHeartbeats 2900000
set_option maxRecDepth 4900

variable (r : ActualU1FiniteRegulator)
local notation "Z" => denominator (n:=r.geometry.n) r.beta
local notation "μ₀" => linkMeasure r.geometry.n

theorem sea_matrix_continuous {n : ℕ} [NeZero n] :
    Continuous (fun p : ℝ × Config n => majoranaExtension p.2 p.1) := by
  unfold majoranaExtension
  exact continuous_const.mul (((Complex.continuous_ofReal.comp continuous_fst).smul
    continuous_const).add ((Complex.continuous_ofReal.comp
      (continuous_const.sub continuous_fst)).smul (continuous_const.smul
      (continuous_const.add (continuous_const.mul
        (polarityExtension_continuous.comp (wilsonH_continuous.comp continuous_snd)))))))

variable {k : ℕ} (f : ℝ → r.gaugeConfig → Fin k → r.slots → ℂ)

def SeaRepresentative : Prop := ∃ g : ℝ × r.gaugeConfig → Fin k → r.slots → ℂ,
  Continuous g ∧ ∀ t U, gaugeDensity r.beta U ≠ 0 → f t U = g (t,U)

theorem sea_weighted_joint (hf : SeaRepresentative r f) :
    Continuous (fun p : ℝ × r.gaugeConfig =>
      (gaugeDensity r.beta p.2 : ℂ) * fieldWord p.2 p.1 k (f p.1 p.2)) := by
  obtain ⟨g,hg,he⟩ := hf
  let A := fun p : ℝ × r.gaugeConfig => orderedMatrix (majoranaExtension p.2 p.1)
  let G := fun p : ℝ × r.gaugeConfig => fun j i => g p j ((slotOrder r.geometry.n).symm i)
  have ha : Continuous A := by
    apply continuous_matrix
    intro i j
    exact (continuous_apply _).comp ((continuous_apply _).comp sea_matrix_continuous)
  have hG : Continuous G := by
    refine continuous_pi fun j => continuous_pi fun i => ?_
    exact (continuous_apply _).comp ((continuous_apply _).comp hg)
  refine ((Complex.continuous_ofReal.comp ((gaugeDensity_continuous r.beta).comp
    continuous_snd)).mul (orderedWord_continuous _ _ A G ha hG)).congr ?_
  rintro ⟨t,U⟩
  by_cases h : gaugeDensity r.beta U = 0
  · simp [h]
  · simp only [Function.comp_apply,fieldWord,he t U h,A,G,majoranaExtension_eq_actual r.beta t U
      (actual_slack_admitted r.beta U h)]

theorem sea_numerator_continuous (hf : SeaRepresentative r f) :
    Continuous (fun t => numerator r.beta t k (f t)) := by
  letI : IsFiniteMeasure μ₀ := by unfold linkMeasure; infer_instance
  let a (t : ℝ) (U : r.gaugeConfig) :=
    (gaugeDensity r.beta U : ℂ) * fieldWord U t k (f t U)
  have c : Continuous a.uncurry := sea_weighted_joint r f hf
  simpa only [setIntegral_univ] using
    continuous_parametric_integral_of_continuous (μ := μ₀) c isCompact_univ

theorem sea_denominator_continuous : Continuous (Z) := by
  have h := sea_numerator_continuous r (k:=0) (fun _ _ j => Fin.elim0 j)
    ⟨fun _ j => Fin.elim0 j,continuous_const,fun _ _ _ => rfl⟩
  simpa only [numerator_empty] using h

theorem sea_ratio_continuous (hf : SeaRepresentative r f) {s : ℝ} (hs : 0 ≤ s) (hs1 : s ≤ 1) :
    ContinuousAt (fun t => expectation r.beta t k (f t)) s :=
  (sea_numerator_continuous r f hf).continuousAt.div
    (sea_denominator_continuous r).continuousAt (sea_nonzero r hs hs1)

#print axioms XuGap.sea_matrix_continuous
#print axioms XuGap.SeaRepresentative
#print axioms XuGap.sea_weighted_joint
#print axioms XuGap.sea_numerator_continuous
#print axioms XuGap.sea_denominator_continuous
#print axioms XuGap.sea_ratio_continuous
end XuGap
