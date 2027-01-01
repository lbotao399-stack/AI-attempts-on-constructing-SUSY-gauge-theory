import IndexTransport.Ranks
import IndexTransport.Frames

/-! Uniform convergence on the given family and constancy of the negative spectral rank. -/

noncomputable section

open Filter Topology Set Function
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
open XuGap (ActualU1FiniteRegulator)
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open XuGap.ActualU1WilsonFrameU01 XuGap.ActualU1WilsonGapAlgebraU01
open XuGap.ActualU1AdmittedPolarityU01
open XuGap.ActualU1PolaritySpectralU01 XuGap.ActualU1PolarityConvergenceU01
namespace IndexTransport

variable {I X : Type} [Fintype I] [DecidableEq I] [Nonempty I] [TopologicalSpace X]

theorem sign_continuous (A : X → Matrix I I ℂ) (s : ∀ x, Covered (A x))
    (c : Continuous A) : Continuous fun x => matrixSign (A x) := by
  unfold matrixSign
  refine (continuous_const.smul c).mul ?_
  apply continuous_tsum (u := fun k : ℕ => (1023/1024:ℝ)^k)
  · intro k
    unfold rest
    fun_prop
  · exact summable_geometric_of_lt_one (by norm_num) (by norm_num)
  · intro k x
    rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (signCoeff_nonneg k)]
    exact ((mul_le_of_le_one_left (norm_nonneg _) (signCoeff_le_one k)).trans
      (norm_pow_le _ _)).trans (pow_le_pow_left₀ (norm_nonneg _) (s x).residual _)

theorem path [PreconnectedSpace X] (A : X → Matrix I I ℂ) (s : ∀ x, Covered (A x))
    (c : Continuous A) (a b : X) : signIndex (A a) = signIndex (A b) := by
  have t := sign_continuous A s c
  have d : Continuous fun x => minus (matrixSign (A x)) :=
    continuous_const.smul (continuous_const.sub t)
  have e := fixed_trace _ d (fun x => minus_sq (s x).involution) a b
  simp only [minus,Matrix.trace_smul,Matrix.trace_sub,smul_eq_mul] at e
  unfold signIndex
  linear_combination e

theorem transport [PreconnectedSpace X] (W : X → WilsonFrame I)
    (s : ∀ x, Small (W x)) (c : Continuous fun x => (W x).H) (a b : X) :
    signIndex (W a).H = signIndex (W b).H :=
  path _ (fun x => covered (s x)) c a b

end IndexTransport

#print axioms IndexTransport.sign_continuous
#print axioms IndexTransport.path
#print axioms IndexTransport.transport
