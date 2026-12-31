import XuGap.ActualU1AdjointAlgebraU01

/-! Literal color cross-product covariance on the old SU(2) adjoint matrix.
The donor's iσ basis has bracket -2 ε; the common factor cancels.
No assumption of arbitrary SO(3) input. Source for pinned native replay. -/
noncomputable section
open scoped Matrix BigOperators
open Matrix Complex
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1AdjointAlgebraU01
namespace LinearJets.RadialColour

def eps (a b c : Fin 3) : ℝ :=
  if (a,b,c) = (0,1,2) ∨ (a,b,c) = (1,2,0) ∨ (a,b,c) = (2,0,1) then 1
  else if (a,b,c) = (0,2,1) ∨ (a,b,c) = (2,1,0) ∨ (a,b,c) = (1,0,2) then -1 else 0

def comm (X Y : Mat2) : Mat2 := X*Y-Y*X

theorem basis_comm (i j : Fin 3) : comm (colorBasis i) (colorBasis j) =
    ∑ a : Fin 3, ((-2 * eps a i j : ℝ) : ℂ) • colorBasis a := by
  fin_cases i <;> fin_cases j <;> ext a b <;> fin_cases a <;> fin_cases b <;>
    norm_num [comm,eps,colorBasis,Fin.sum_univ_three,Fin.sum_univ_two,Matrix.mul_apply,Complex.I_sq]

theorem comm_ad (u : SU2) (X Y : Mat2) :
    comm (fundamental u*X*star (fundamental u)) (fundamental u*Y*star (fundamental u)) =
      fundamental u*comm X Y*star (fundamental u) := by
  unfold comm
  have eq (A B : Mat2) :
      (fundamental u*A*star (fundamental u))*(fundamental u*B*star (fundamental u)) =
        fundamental u*(A*B)*star (fundamental u) := by
    calc
      _ = fundamental u*A*(star (fundamental u)*fundamental u)*B*star (fundamental u) := by noncomm_ring
      _ = _ := by rw [fund_unitaryL]; simp only [mul_one]; noncomm_ring
  rw [eq,eq]
  noncomm_ring

theorem coeff_basis_comm (a i j : Fin 3) :
    colorCoeff (comm (colorBasis i) (colorBasis j)) a = -2 * eps a i j := by
  rw [basis_comm,colorCoeff_sum]
  simp [colorCoeff_smul,colorCoeff_basis]

/-- Concrete identity on actual old adjColor rows. -/
theorem adjColor_eps (u : SU2) (a i j : Fin 3) :
    ∑ b : Fin 3, ∑ c : Fin 3, eps a b c * adjColor u b i * adjColor u c j =
      ∑ k : Fin 3, adjColor u a k * eps k i j := by
  -- The following finite equality is purely the distributivity formula for
  -- the commutator, preserving the two independent color indices.
  have l : comm (∑ b : Fin 3,(adjColor u b i:ℂ) • colorBasis b)
      (∑ c : Fin 3,(adjColor u c j:ℂ) • colorBasis c) =
    ∑ b : Fin 3,∑ c : Fin 3, ((adjColor u b i*adjColor u c j:ℝ):ℂ) • comm (colorBasis b) (colorBasis c) := by
    simp only [comm,Fin.sum_univ_three,add_mul,mul_add,smul_mul_assoc,mul_smul_comm,
      smul_smul,smul_sub,Complex.ofReal_mul]
    abel
  have r : fundamental u*(∑ k : Fin 3,((-2*eps k i j:ℝ):ℂ) • colorBasis k)*star (fundamental u) =
      ∑ k : Fin 3,((-2*eps k i j:ℝ):ℂ) • (fundamental u*colorBasis k*star (fundamental u)) := by
    simp [Matrix.mul_sum,Matrix.sum_mul,mul_smul_comm,smul_mul_assoc]
  have h := comm_ad u (colorBasis i) (colorBasis j)
  rw [adjoint_expand u i,adjoint_expand u j,l,basis_comm i j,r] at h
  have q := congrArg (fun X : Mat2 => colorCoeff X a) h
  simp only [colorCoeff_sum,colorCoeff_smul,coeff_basis_comm,←adjColor_eq_colorCoeff] at q
  simp_rw [mul_assoc,show (-2:ℝ) = -(2:ℝ) from rfl] at q
  -- finite sums with common nonzero scalar -2 cancel
  simp [Fin.sum_univ_three] at q ⊢
  linarith

#print axioms LinearJets.RadialColour.basis_comm
#print axioms LinearJets.RadialColour.comm_ad
#print axioms LinearJets.RadialColour.adjColor_eps
end LinearJets.RadialColour
