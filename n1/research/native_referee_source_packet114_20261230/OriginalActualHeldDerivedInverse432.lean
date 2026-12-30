import OriginalActualHeldDeterminantDerivative432
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Data.Matrix.Basis

/-! For the actual selected covariance curve, inverse differentiability
is derived, not supplied independently. The genuine finite matrix
curve is reconstructed from its actual entry derivatives and the
true local inverse equation identifies the same selected Q. -/
noncomputable section
open Matrix Filter Topology
open scoped BigOperators Matrix.Norms.L2Operator
namespace XuGap.OriginalActualHeldDerivedInverse432
variable {I:Type*} [Fintype I] [DecidableEq I]

theorem matrix_curve_derivative (C:ℝ→Matrix I I ℝ) (C':Matrix I I ℝ) (x:ℝ)
    (hC:∀ i j,HasDerivAt (fun t=>C t i j) (C' i j) x):
    HasDerivAt C C' x:=by
  have he:(fun t=>∑ i:I,∑ j:I,C t i j • Matrix.single i j (1:ℝ))=C:=by
    funext t
    simp only [Matrix.smul_single,smul_eq_mul,mul_one]
    exact (Matrix.matrix_eq_sum_single (C t)).symm
  have hv:(∑ i:I,∑ j:I,C' i j • Matrix.single i j (1:ℝ))=C':=by
    simp only [Matrix.smul_single,smul_eq_mul,mul_one]
    exact (Matrix.matrix_eq_sum_single C').symm
  rw [←he,←hv]
  apply HasDerivAt.fun_sum
  intro i _
  apply HasDerivAt.fun_sum
  intro j _
  exact (hC i j).smul_const (Matrix.single i j (1:ℝ))

def entry (i j:I):Matrix I I ℝ→L[ℝ]ℝ :=
  ({toFun:=fun M:Matrix I I ℝ=>M i j
    map_add':=by intro A B; rfl
    map_smul':=by intro c A; rfl}:Matrix I I ℝ→ₗ[ℝ]ℝ).toContinuousLinearMap

theorem actual_inverse_curve_from_covariance
    {C Q:ℝ→Matrix I I ℝ} {C':Matrix I I ℝ} {x:ℝ}
    (hC:∀ i j,HasDerivAt (fun t=>C t i j) (C' i j) x)
    (hcq:C x*Q x=1) (hqc:Q x*C x=1) (hinv:∀ᶠ t in 𝓝 x,C t*Q t=1):
    HasDerivAt Q (-(Q x*C'*Q x)) x:=by
  let U:(Matrix I I ℝ)ˣ:=⟨C x,Q x,hcq,hqc⟩
  have h:= (hasFDerivAt_ringInverse (𝕜:=ℝ) U).comp_hasDerivAt x (matrix_curve_derivative C C' x hC)
  have h' : HasDerivAt (fun t=>Ring.inverse (C t)) (-(Q x*C'*Q x)) x:=by
    simpa [U,ContinuousLinearMap.mulLeftRight_apply,Function.comp_def] using h
  have he:Q=ᶠ[𝓝 x](fun t=>Ring.inverse (C t)):=hinv.mono fun t ht=>by
    let u:(Matrix I I ℝ)ˣ:=⟨C t,Q t,ht,mul_eq_one_comm.mp ht⟩
    change Q t=Ring.inverse (u:Matrix I I ℝ)
    rw [Ring.inverse_unit]
    rfl
  exact h'.congr_of_eventuallyEq he

theorem actual_inverse_entry_from_covariance
    {C Q:ℝ→Matrix I I ℝ} {C':Matrix I I ℝ} {x:ℝ}
    (hC:∀ i j,HasDerivAt (fun t=>C t i j) (C' i j) x)
    (hcq:C x*Q x=1) (hqc:Q x*C x=1) (hinv:∀ᶠ t in 𝓝 x,C t*Q t=1)
    (i j:I):
    HasDerivAt (fun t=>Q t i j) ((-(Q x*C'*Q x)) i j) x:=
  (entry i j).hasFDerivAt.comp_hasDerivAt x (actual_inverse_curve_from_covariance hC hcq hqc hinv)

end XuGap.OriginalActualHeldDerivedInverse432
#print axioms XuGap.OriginalActualHeldDerivedInverse432.matrix_curve_derivative
#print axioms XuGap.OriginalActualHeldDerivedInverse432.actual_inverse_curve_from_covariance
#print axioms XuGap.OriginalActualHeldDerivedInverse432.actual_inverse_entry_from_covariance
