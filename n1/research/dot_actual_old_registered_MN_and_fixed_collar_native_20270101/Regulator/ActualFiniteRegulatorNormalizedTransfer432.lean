import ActualFiniteRegulatorProductDerivative432
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
open MeasureTheory Finset Set
open scoped BigOperators
noncomputable section
namespace ActualFiniteRegulatorProduct
variable {X P : Type*} [MeasurableSpace X] [DecidableEq P]

def N (μ : Measure X) (ps : Finset P) (w δ : P → X → ℂ) (F : X → ℂ) (z : ℂ) : ℂ :=
  ∫ x, value ps w δ F z x ∂μ

def J (μ : Measure X) (ps : Finset P) (w δ : P → X → ℂ) (F : X → ℂ) (z : ℂ) : ℂ :=
  ∫ x, marker ps w δ F z x ∂μ

theorem J_continuous (μ : Measure X) (ps : Finset P) (w δ : P → X → ℂ) (F : X → ℂ)
    (hI : ∀ T ∈ ps.powerset, Integrable (coeff ps w δ F T) μ) :
    Continuous (J μ ps w δ F) := by
  have he : J μ ps w δ F = fun z => ∑ T ∈ ps.powerset,
      ((T.card : ℂ) * z ^ (T.card-1)) * ∫ x, coeff ps w δ F T x ∂μ := by
    funext z
    unfold J
    simp_rw [marker_expansion]
    rw [integral_finsetSum]
    · simp only [integral_const_mul]
    · intro T hT
      exact (hI T hT).const_mul _
  rw [he]
  exact continuous_finsetSum _ (fun T hT => (continuous_const.mul (continuous_id.pow _)).mul continuous_const)

theorem N_continuous (μ : Measure X) (ps : Finset P) (w δ : P → X → ℂ) (F : X → ℂ)
    (hI : ∀ T ∈ ps.powerset, Integrable (coeff ps w δ F T) μ) :
    Continuous (N μ ps w δ F) := by
  apply @Differentiable.continuous ℂ
  intro z
  exact (integral_deriv μ ps w δ F hI z).differentiableAt

def normalized (μ : Measure X) (ps : Finset P) (w δ : P → X → ℂ) (F V : X → ℂ) (z : ℂ) : ℂ :=
  N μ ps w δ F z / N μ ps w δ V z

def connected (μ : Measure X) (ps : Finset P) (w δ : P → X → ℂ) (F V : X → ℂ) (z : ℂ) : ℂ :=
  (J μ ps w δ F z - normalized μ ps w δ F V z * J μ ps w δ V z) / N μ ps w δ V z

theorem normalized_deriv (μ : Measure X) (ps : Finset P) (w δ : P → X → ℂ) (F V : X → ℂ)
    (hF : ∀ T ∈ ps.powerset, Integrable (coeff ps w δ F T) μ)
    (hV : ∀ T ∈ ps.powerset, Integrable (coeff ps w δ V T) μ)
    (z : ℂ) (hD : N μ ps w δ V z ≠ 0) :
    HasDerivAt (normalized μ ps w δ F V) (connected μ ps w δ F V z) z := by
  have hN : HasDerivAt (N μ ps w δ F) (J μ ps w δ F z) z := integral_deriv μ ps w δ F hF z
  have hV' : HasDerivAt (N μ ps w δ V) (J μ ps w δ V z) z := integral_deriv μ ps w δ V hV z
  have h := hN.div hV' hD
  have he : (J μ ps w δ F z * N μ ps w δ V z - N μ ps w δ F z * J μ ps w δ V z) /
      N μ ps w δ V z ^ 2 = connected μ ps w δ F V z := by
    unfold connected normalized
    field_simp
  rwa [he] at h

theorem normalized_transfer (μ : Measure X) (ps : Finset P) (w δ : P → X → ℂ) (F V : X → ℂ)
    (hF : ∀ T ∈ ps.powerset, Integrable (coeff ps w δ F T) μ)
    (hV : ∀ T ∈ ps.powerset, Integrable (coeff ps w δ V T) μ)
    (hD : ∀ z : ℝ, z ∈ Icc (0:ℝ) 1 → N μ ps w δ V (z:ℂ) ≠ 0) :
    normalized μ ps w δ F V 1 - normalized μ ps w δ F V 0 =
      ∫ z in (0:ℝ)..1, connected μ ps w δ F V (z:ℂ) := by
  have hN := N_continuous μ ps w δ F hF
  have hV' := N_continuous μ ps w δ V hV
  have hJF := J_continuous μ ps w δ F hF
  have hJV := J_continuous μ ps w δ V hV
  have hN' : Continuous (fun z : ℝ => N μ ps w δ F (z:ℂ)) := hN.comp Complex.continuous_ofReal
  have hV'' : Continuous (fun z : ℝ => N μ ps w δ V (z:ℂ)) := hV'.comp Complex.continuous_ofReal
  have hconn : ContinuousOn (fun z : ℝ => connected μ ps w δ F V (z:ℂ)) (Icc 0 1) := by
    unfold connected normalized
    exact (((hJF.comp Complex.continuous_ofReal).continuousOn.sub
      ((hN'.continuousOn.div hV''.continuousOn hD).mul (hJV.comp Complex.continuous_ofReal).continuousOn)).div hV''.continuousOn hD)
  have hder (z : ℝ) (hz : z ∈ Set.uIcc (0:ℝ) 1) :
      HasDerivAt (fun y : ℝ => normalized μ ps w δ F V (y:ℂ))
        (connected μ ps w δ F V (z:ℂ)) z := by
    rw [Set.uIcc_of_le zero_le_one] at hz
    exact (normalized_deriv μ ps w δ F V hF hV (z:ℂ) (hD z hz)).comp_ofReal
  have hi : IntervalIntegrable (fun z : ℝ => connected μ ps w δ F V (z:ℂ)) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    simpa [Set.uIcc_of_le zero_le_one] using hconn
  simpa using (intervalIntegral.integral_eq_sub_of_hasDerivAt hder hi).symm

#print axioms J_continuous
#print axioms N_continuous
#print axioms normalized_deriv
#print axioms normalized_transfer
end ActualFiniteRegulatorProduct
