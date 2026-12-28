import XuGap.AxialGenerator
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Exact matrix-exponential transport and a scalar source ODE
-/

noncomputable section
open Matrix NormedSpace
open scoped Matrix.L2OpNorm
namespace XuGap

variable {I : Type*} [Fintype I] [DecidableEq I] {k : ℕ}

def flowingRows (B : Matrix (Fin k) I ℂ) (T : CBlock I) (t : ℂ) : Matrix (Fin k) I ℂ :=
  B * exp ℂ (t • T)

theorem flowingRows_zero (B : Matrix (Fin k) I ℂ) (T : CBlock I) :
    flowingRows B T 0 = B := by
  rw [flowingRows,zero_smul,exp_zero,Matrix.mul_one]

theorem flowingRows_derivative (B : Matrix (Fin k) I ℂ) (T : CBlock I)
    (t : ℂ) (i : Fin k) (j : I) :
    HasDerivAt (fun z => flowingRows B T z i j) ((flowingRows B T t * T) i j) t := by
  let L : CBlock I →ₗ[ℂ] ℂ :=
    { toFun := fun M => (B * M) i j
      map_add' := fun X Y => by rw [Matrix.mul_add,add_apply]
      map_smul' := fun a X => by rw [Matrix.mul_smul,smul_apply]; rfl }
  have he := L.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_exp_smul_const T t)
  rw [flowingRows,Matrix.mul_assoc]
  exact he

theorem source_scalar_ode (f : ℂ → ℂ) (ν : ℂ) (hf : ∀ t, HasDerivAt f (ν * f t) t) (t : ℂ) :
    f t = Complex.exp (t*ν) * f 0 := by
  let g (z : ℂ) := Complex.exp (-(z*ν)) * f z
  have hg (z : ℂ) : HasDerivAt g 0 z := by
    have he := (((hasDerivAt_id' z).mul_const ν).neg.cexp).mul (hf z)
    convert he using 1
    ring
  have he := is_const_of_deriv_eq_zero (f := g) (fun z => (hg z).differentiableAt)
    (fun z => (hg z).deriv) t 0
  simp only [g,zero_mul,neg_zero,Complex.exp_zero,one_mul] at he
  rw [← he,← mul_assoc,← Complex.exp_add,add_neg_cancel,Complex.exp_zero,one_mul]

end XuGap

#print axioms XuGap.flowingRows_zero
#print axioms XuGap.flowingRows_derivative
#print axioms XuGap.source_scalar_ode
