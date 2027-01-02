import Su2Network.Fundamental

/-! The commutator in the fixed i-Pauli basis fixes the sign, orientation and factor of two of the adjoint generators. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
namespace XuGap.Su2Construction.Network
open XuGap.Su2Construction.Scalar
open XuGap.Su2Construction.Fine
open XuGap.Su2Construction.Weighted
open XuGap.Su2Construction.Block
open ActualU1GaugeAdmissionU01 ActualU1AdjointAlgebraU01
open ActualU1WilsonFrameU01 ActualU1AdmittedPolarityU01
open ActualU1BlockShiftU01 ActualU1PolaritySpectralU01
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open OriginalMeasure OriginalMeasure.Occupied WardGram
attribute [local instance] slot_nonzero
set_option maxHeartbeats 1100000
set_option maxRecDepth 4400

variable {n l : ℕ}

def column (j : Fin 3) : ColorM →ₗ[ℂ] Mat2 where
  toFun A := ∑ i, A i j • colorBasis i
  map_add' A B := by simp [add_smul,Finset.sum_add_distrib]
  map_smul' r A := by simp [Finset.smul_sum,smul_smul]

theorem column_one (j : Fin 3) : column j 1 = colorBasis j := by
  simp [column,Matrix.one_apply,ite_smul]

theorem column_unique (A B : ColorM) (h : ∀ j, column j A = column j B) : A = B := by
  ext i j
  have hh (p q : Fin 2) := congrArg (fun X : Mat2 => X p q) (h j)
  have h₁ := hh 0 1
  have h₂ := hh 1 0
  have h₃ := hh 0 0
  simp [column,Fin.sum_univ_three] at h₁ h₂ h₃
  fin_cases i
  · change A 0 j = B 0 j
    apply mul_right_cancel₀ Complex.I_ne_zero
    linear_combination (h₁+h₂)/2
  · change A 1 j = B 1 j
    linear_combination (h₁-h₂)/2
  exact h₃

theorem basis_bracket (i j : Fin 3) :
    column j (generator i) =
      ((1/2:ℂ) • colorBasis i) * colorBasis j - colorBasis j * ((1/2:ℂ) • colorBasis i) := by
  fin_cases i <;> fin_cases j <;> ext p q <;> fin_cases p <;> fin_cases q <;>
    simp (config := {decide := true}) [column,Fin.sum_univ_three,generator,
      Matrix.stdBasisMatrix,Matrix.mul_apply,Fin.sum_univ_two,
      show (1:Fin 3)+2=0 by decide,show (2:Fin 3)+1=0 by decide,
      show (2:Fin 3)+2=1 by decide,show (1:Fin 3)+1=2 by decide,
      Complex.I_mul_I] <;> ring_nf <;> simp [Complex.I_sq]

def adjointAxis (z : Fin 3 → ℂ) : ColorM := ∑ i, z i • generator i

theorem component_bracket (z : Fin 3 → ℂ) (j : Fin 3) :
    column j (adjointAxis z) =
      fundamentalAxis z * colorBasis j - colorBasis j * fundamentalAxis z := by
  simp only [adjointAxis,fundamentalAxis,map_sum,map_smul,basis_bracket,Finset.sum_mul,
    Finset.mul_sum,smul_mul_assoc,mul_smul_comm,smul_sub,Finset.sum_sub_distrib]

theorem column_mul (A B : ColorM) (j : Fin 3) :
    column j (A*B) = ∑ i, B i j • column i A := by
  simp only [column,LinearMap.coe_mk,AddHom.coe_mk,Matrix.mul_apply,
    Finset.sum_smul,Finset.smul_sum,smul_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro k _
  rw [mul_comm]

theorem bracket (z : Fin 3 → ℂ) (A : ColorM) (j : Fin 3) :
    column j (adjointAxis z * A) =
      fundamentalAxis z * column j A - column j A * fundamentalAxis z := by
  rw [column_mul]
  simp only [component_bracket,smul_sub,Finset.sum_sub_distrib]
  simp only [column,LinearMap.coe_mk,AddHom.coe_mk,Finset.sum_mul,Finset.mul_sum,
    smul_mul_assoc,mul_smul_comm]

end XuGap.Su2Construction.Network
end
