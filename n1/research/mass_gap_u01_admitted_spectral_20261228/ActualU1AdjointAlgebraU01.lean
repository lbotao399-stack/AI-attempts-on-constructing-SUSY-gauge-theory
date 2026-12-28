import XuGap.ActualU1GaugeAdmissionU01
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Linarith
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
namespace XuGap.ActualU1AdjointAlgebraU01
noncomputable section
open scoped Matrix BigOperators Matrix.L2OpNorm
open Complex
open ActualFiniteSU2OverlapU01 ActualU1GaugeAdmissionU01
abbrev Mat3 := Matrix (Fin 3) (Fin 3) ℂ

@[simp] theorem colorBasis_zero : colorBasis 0=!![0,I;I,0] := rfl
@[simp] theorem colorBasis_one : colorBasis 1=!![0,1;-1,0] := rfl
@[simp] theorem colorBasis_two : colorBasis 2=!![I,0;0,-I] := rfl

def colorCoeff (A : Mat2) (a : Fin 3) : ℝ :=
  -(1/2:ℝ)*traceReal (colorBasis a*A)

theorem colorBasis_skew (a : Fin 3) : star (colorBasis a)=-colorBasis a := by
  fin_cases a <;> ext i j <;> fin_cases i <;> fin_cases j <;> norm_num [colorBasis]

theorem colorBasis_trace (a : Fin 3) : Matrix.trace (colorBasis a)=0 := by
  fin_cases a <;> norm_num [colorBasis,Matrix.trace,Fin.sum_univ_two]

theorem colorCoeff_formula (A : Mat2) :
    colorCoeff A 0=((A 0 1).im+(A 1 0).im)/2 ∧
    colorCoeff A 1=((A 0 1).re-(A 1 0).re)/2 ∧
    colorCoeff A 2=((A 0 0).im-(A 1 1).im)/2 := by
  constructor
  · norm_num [colorCoeff,traceReal,Matrix.trace,Matrix.mul_apply,Matrix.vecMul,dotProduct,Fin.sum_univ_two,
      Complex.add_re,Complex.mul_re] <;> ring
  constructor
  · norm_num [colorCoeff,traceReal,Matrix.trace,Matrix.mul_apply,Matrix.vecMul,dotProduct,Fin.sum_univ_two,
      Complex.add_re,Complex.mul_re] <;> ring
  · norm_num [colorCoeff,traceReal,Matrix.trace,Matrix.mul_apply,Matrix.vecMul,dotProduct,Fin.sum_univ_two,
      Complex.add_re,Complex.mul_re,
      show (2:Fin 3)=Fin.succ (Fin.succ 0) from rfl] <;> ring

theorem colorCoeff_basis (a b : Fin 3) :
    colorCoeff (colorBasis b) a=if a=b then 1 else 0 := by
  fin_cases a <;> fin_cases b <;> norm_num [colorCoeff,traceReal,colorBasis,
    Matrix.trace,Matrix.mul_apply,Fin.sum_univ_two,Complex.add_re,Complex.mul_re,
    show (2:Fin 3)=Fin.succ (Fin.succ 0) from rfl]

theorem skew_traceless_expand (A : Mat2) (hA : star A=-A)
    (htr : Matrix.trace A=0) : A=∑ a : Fin 3,(colorCoeff A a:ℂ) • colorBasis a := by
  have h00 := congrArg (fun M : Mat2 => M 0 0) hA
  have h01 := congrArg (fun M : Mat2 => M 1 0) hA
  have hdiag : A 0 0 + A 1 1=0 := by simpa [Matrix.trace,Fin.sum_univ_two] using htr
  have h00r := congrArg Complex.re h00
  have h01r := congrArg Complex.re h01
  have h01i := congrArg Complex.im h01
  have hdre := congrArg Complex.re hdiag
  have hdim := congrArg Complex.im hdiag
  simp [Complex.conj_re,Complex.conj_im,Complex.neg_re,Complex.neg_im,
    Complex.add_re,Complex.add_im] at h00r h01r h01i hdre hdim
  rcases colorCoeff_formula A with ⟨h0,h1,h2⟩
  rw [Fin.sum_univ_three,h0,h1,h2]
  simp only [colorBasis_zero,colorBasis_one,colorBasis_two]
  ext i j
  fin_cases i <;> fin_cases j <;>
    apply Complex.ext <;> norm_num [Complex.add_re,Complex.add_im,
      Complex.mul_re,Complex.mul_im,show (2:Fin 3)=Fin.succ (Fin.succ 0) from rfl] <;>
    linarith

theorem colorCoeff_add (A B : Mat2) (a : Fin 3) :
    colorCoeff (A+B) a=colorCoeff A a+colorCoeff B a := by
  simp [colorCoeff,traceReal,mul_add,Matrix.trace_add,Complex.add_re]

theorem colorCoeff_smul (c : ℝ) (A : Mat2) (a : Fin 3) :
    colorCoeff ((c:ℂ) • A) a=c*colorCoeff A a := by
  simp [colorCoeff,traceReal,mul_smul_comm,Matrix.trace_smul,Complex.mul_re] <;> ring

theorem colorCoeff_sum {α : Type*} [Fintype α] (f : α→Mat2) (a : Fin 3) :
    colorCoeff (∑ i,f i) a=∑ i,colorCoeff (f i) a := by
  classical
  have h : ∀ s : Finset α, colorCoeff (∑ i ∈ s,f i) a=∑ i ∈ s,colorCoeff (f i) a := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [colorCoeff,traceReal]
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi,Finset.sum_insert hi,colorCoeff_add,ih]
  exact h Finset.univ

theorem adjColor_eq_colorCoeff (u : SU2) (a b : Fin 3) :
    adjColor u a b=colorCoeff (fundamental u*colorBasis b*star (fundamental u)) a := by
  simp [adjColor,colorCoeff,mul_assoc]

theorem adjoint_expand (u : SU2) (b : Fin 3) :
    fundamental u * colorBasis b * star (fundamental u) =
      ∑ a : Fin 3,(adjColor u a b:ℂ) • colorBasis a := by
  have hs : star (fundamental u*colorBasis b*star (fundamental u)) =
      -(fundamental u*colorBasis b*star (fundamental u)) := by
    simp [star_mul,colorBasis_skew,mul_assoc]
  have ht : Matrix.trace (fundamental u*colorBasis b*star (fundamental u))=0 := by
    rw [Matrix.trace_mul_comm,←mul_assoc,fund_unitaryL,one_mul,colorBasis_trace]
  rw [skew_traceless_expand _ hs ht]
  apply Finset.sum_congr rfl
  intro a ha
  rw [adjColor_eq_colorCoeff]

def adMatrix (u : SU2) : Mat3 := fun a b => (adjColor u a b:ℂ)

theorem fund_one : fundamental (1:SU2)=1 := rfl

theorem adjoint_one : adMatrix (1:SU2)=1 := by
  ext a b
  unfold adMatrix adjColor
  rw [fund_one,star_one]
  simp only [one_mul,mul_one]
  change (colorCoeff (colorBasis b) a:ℂ)=_
  rw [colorCoeff_basis]
  split <;> rename_i h <;> simp [Matrix.one_apply,h]

theorem adjoint_inverse (u : SU2) : adMatrix u⁻¹=star (adMatrix u) := by
  ext a b
  change (adjColor u⁻¹ a b:ℂ)=star (adjColor u b a:ℂ)
  rw [show star (adjColor u b a:ℂ)=(adjColor u b a:ℂ) by simp]
  congr 1
  unfold adjColor traceReal
  rw [fund_inv,star_star]
  congr 2
  rw [show colorBasis a*star (fundamental u)*colorBasis b*fundamental u =
    (colorBasis a*star (fundamental u))*(colorBasis b*fundamental u) by noncomm_ring,
    show colorBasis b*fundamental u*colorBasis a*star (fundamental u) =
    (colorBasis b*fundamental u)*(colorBasis a*star (fundamental u)) by noncomm_ring,
    Matrix.trace_mul_comm]

theorem adjoint_mul (u v : SU2) : adMatrix (u*v)=adMatrix u*adMatrix v := by
  ext a b
  unfold adMatrix
  rw [adjColor_eq_colorCoeff]
  rw [fund_mul,star_mul,show fundamental u*fundamental v*colorBasis b*
      (star (fundamental v)*star (fundamental u))=
    fundamental u*(fundamental v*colorBasis b*star (fundamental v))*star (fundamental u) by noncomm_ring,
    adjoint_expand v]
  simp_rw [Matrix.mul_sum,Matrix.sum_mul,mul_smul_comm,smul_mul_assoc,colorCoeff_sum,colorCoeff_smul]
  simp only [Complex.ofReal_sum,Complex.ofReal_mul,Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro j hj
  simp only [adjColor_eq_colorCoeff,mul_comm]

theorem adjoint_unitaryL (u : SU2) : star (adMatrix u)*adMatrix u=1 := by
  rw [←adjoint_inverse,←adjoint_mul,inv_mul_cancel,adjoint_one]
theorem adjoint_unitaryR (u : SU2) : adMatrix u*star (adMatrix u)=1 := by
  rw [←adjoint_inverse,←adjoint_mul,mul_inv_cancel,adjoint_one]

theorem adjoint_trace_real (u : SU2) :
    (Matrix.trace (adMatrix u)).re=4*(fundamental u 0 0).re^2-1 := by
  let z := fundamental u 0 0
  let w := fundamental u 0 1
  have hU : fundamental u=!![z,w;-star w,star z] := fundamental_form u
  have hu := congrArg (fun A : Mat2 => (A 0 0).re) (fund_unitaryR u)
  rw [hU] at hu
  norm_num [Matrix.mul_apply,Fin.sum_univ_two,Matrix.one_apply,Complex.add_re,Complex.mul_re,
    Complex.conj_re,Complex.conj_im] at hu
  change (Matrix.trace (adMatrix u)).re=4*z.re^2-1
  unfold adMatrix adjColor traceReal
  rw [hU]
  norm_num [Matrix.trace,Matrix.mul_apply,Matrix.vecMul,dotProduct,Fin.sum_univ_two,
    Fin.sum_univ_three,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,
    Complex.conj_re,Complex.conj_im,Complex.neg_re,Complex.neg_im] <;> nlinarith

#print axioms adjoint_trace_real
#print axioms skew_traceless_expand
#print axioms adjoint_expand
#print axioms adjoint_mul
#print axioms adjoint_inverse
#print axioms adjoint_unitaryL
#print axioms adjoint_unitaryR
end
end XuGap.ActualU1AdjointAlgebraU01

-- Explicit audit-only public helper reports; original proof bodies unchanged.
#print axioms XuGap.ActualU1AdjointAlgebraU01.adjColor_eq_colorCoeff
#print axioms XuGap.ActualU1AdjointAlgebraU01.adjoint_one
#print axioms XuGap.ActualU1AdjointAlgebraU01.colorBasis_skew
#print axioms XuGap.ActualU1AdjointAlgebraU01.colorBasis_trace
#print axioms XuGap.ActualU1AdjointAlgebraU01.colorCoeff_add
#print axioms XuGap.ActualU1AdjointAlgebraU01.colorCoeff_basis
#print axioms XuGap.ActualU1AdjointAlgebraU01.colorCoeff_formula
#print axioms XuGap.ActualU1AdjointAlgebraU01.colorCoeff_smul
#print axioms XuGap.ActualU1AdjointAlgebraU01.colorCoeff_sum
#print axioms XuGap.ActualU1AdjointAlgebraU01.fund_one
