import OddCartan

/-! Spin selector and scalar kinetic energy of the actual Wilson matrix.
Spin indices are zero-based, and the negative grading vector at index two
is the unique common null vector of the two selector terms up to scale. -/
set_option autoImplicit false
set_option maxRecDepth 6000
noncomputable section
open YM YM.Lattice YM.CF YM.CF.SU YM.CF.Lat
open Actual1655.Physical Actual1655.Transport Actual1655.Spectral
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator Kronecker
attribute [local instance] opCStarAlgebra
namespace Actual1655.EvenFlux

variable {I : Type} [Fintype I] [DecidableEq I]

theorem scalarLap_formula (W : WilsonFrame I) :
    (∑ i, W.lap i) = 1 + (1/2 : ℝ) • (W.H0 + star W.H0) := by
  have h : W.H0 + star W.H0 = (-1 + -1) + ((∑ i, W.lap i) + ∑ i, W.lap i) := by
    simp only [WilsonFrame.H0,star_add,star_neg,star_one,star_sum]
    rw [add_add_add_comm,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [W.star_inc,WilsonFrame.inc]
    abel
  rw [h]
  module

def planeSelector (W : WilsonFrame I) (i j : Axis) : Op I :=
  (1/2 : ℝ) • (1 + Complex.I • (W.gamma i * W.gamma j))

def spinSelector (W : WilsonFrame I) : Op I :=
  planeSelector W 0 1 + planeSelector W 2 3

theorem planeSelector_chir (W : WilsonFrame I) (i j : Axis) :
    W.chir * planeSelector W i j * W.chir = planeSelector W i j := by
  have h : W.chir * (W.gamma i * W.gamma j) = W.gamma i * W.gamma j * W.chir := by
    rw [← mul_assoc,W.graded,neg_mul,mul_assoc,W.graded,mul_neg,neg_neg,mul_assoc]
  rw [planeSelector,Algebra.mul_smul_comm,Algebra.smul_mul_assoc,mul_add,mul_one,
    Algebra.mul_smul_comm,h,add_mul,Algebra.smul_mul_assoc,mul_assoc,W.chirSq,mul_one]

theorem spinSelector_chir (W : WilsonFrame I) :
    W.chir * spinSelector W * W.chir = spinSelector W := by
  rw [spinSelector,mul_add,add_mul,planeSelector_chir,planeSelector_chir]

def spinWeights : SpinIdx → ℂ := ![1,1,0,2]

theorem gamma_selector :
    (1/2 : ℝ) • (1 + Complex.I • (gammaOp 0 * gammaOp 1)) +
    (1/2 : ℝ) • (1 + Complex.I • (gammaOp 2 * gammaOp 3)) =
      Matrix.diagonal spinWeights := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mul_apply,Fin.sum_univ_succ,SpinIdx,Matrix.diagonal_apply,
      Matrix.one_apply,gammaOp,spinWeights,Complex.real_smul,Matrix.cons_val_two,Matrix.cons_val_three]

theorem gamma_e2_01 :
    gammaOp 1 *ᵥ (Pi.single 2 1 : SpinIdx → ℂ) =
      Complex.I • (gammaOp 0 *ᵥ (Pi.single 2 1 : SpinIdx → ℂ)) := by
  funext i
  fin_cases i <;> norm_num [Matrix.mulVec_single,gammaOp,SpinIdx,Matrix.cons_val_two,Matrix.cons_val_three]

theorem gamma_e2_23 :
    gammaOp 3 *ᵥ (Pi.single 2 1 : SpinIdx → ℂ) =
      Complex.I • (gammaOp 2 *ᵥ (Pi.single 2 1 : SpinIdx → ℂ)) := by
  funext i
  fin_cases i <;> norm_num [Matrix.mulVec_single,gammaOp,SpinIdx,Matrix.cons_val_two,Matrix.cons_val_three]

variable {N : Side}

theorem line_selector (φ : Edge (Site N) → ℝ) (c : Slot) :
    spinSelector (lineFrame φ c) = Matrix.diagonal (fun x : LineSite N => spinWeights x.2.1) := by
  let S := spin N (Fin 1)
  change (1/2 : ℝ) • (1 + Complex.I • (S (gammaOp 0) * S (gammaOp 1))) +
    (1/2 : ℝ) • (1 + Complex.I • (S (gammaOp 2) * S (gammaOp 3))) = _
  have add (A B) : S (A + B) = S A + S B := by
    ext ⟨x,i,a⟩ ⟨y,j,b⟩
    by_cases eq : x = y <;> simp [S,spin,jump,add_mul,eq]
  have scaleC (z : ℂ) (A) : S (z • A) = z • S A := by
    ext ⟨x,i,a⟩ ⟨y,j,b⟩
    simp [S,spin,jump,mul_assoc,mul_ite]
  have scaleR (z : ℝ) (A) : S (z • A) = z • S A := by
    simpa only [Complex.coe_smul] using scaleC (z:ℂ) A
  have mul (A B) : S A * S B = S (A * B) := spin_mul ..
  have one : S 1 = 1 := spin_one ..
  rw [mul,mul,← scaleC,← scaleC,← one,← add,← add,← scaleR,← scaleR,← add,gamma_selector]
  ext ⟨x,i,a⟩ ⟨y,j,b⟩
  simp [S,spin,jump,Matrix.diagonal_apply,Matrix.one_apply,show a = b from Subsingleton.elim _ _]
  split_ifs <;> grind

theorem firstLine_selector (N : Side) (l : Label) (α : Axis → ℝ) :
    spinSelector (firstLine N l α) =
      Matrix.diagonal (fun x : LineSite N => spinWeights x.2.1) :=
  line_selector (angle l α) (0,0)

#print axioms scalarLap_formula
#print axioms planeSelector_chir
#print axioms spinSelector_chir
#print axioms gamma_selector
#print axioms gamma_e2_01
#print axioms gamma_e2_23
#print axioms line_selector
#print axioms firstLine_selector
end Actual1655.EvenFlux
