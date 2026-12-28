import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.Ring
namespace XuGap.ActualU2CauchyBinetLabeled
noncomputable section
open scoped Matrix BigOperators
open Equiv Equiv.Perm Finset
variable {I J:Type*} [Fintype I] [DecidableEq I] [Fintype J]
theorem determinant_rectangular_expand (A:Matrix I J ℂ) (B:Matrix J I ℂ):
    (A*B).det=∑ f:I→J,(A.submatrix id f).det * ∏ i,B (f i) i := by
  classical
  calc
    _ = ∑ f:I→J,∑ σ:Perm I,((sign σ:ℤ):ℂ)*∏ i,A (σ i) (f i)*B (f i) i := by
      simp only [Matrix.det_apply',Matrix.mul_apply,Finset.prod_univ_sum,Finset.mul_sum,Fintype.piFinset_univ]
      rw [Finset.sum_comm]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro f _
      simp only [Matrix.det_apply',Matrix.submatrix_apply,id_eq,Finset.sum_mul,Finset.prod_mul_distrib]
      apply Finset.sum_congr rfl
      intro σ _
      ring
theorem determinant_cauchy_binet_labeled (A:Matrix I J ℂ) (B:Matrix J I ℂ):
    (∑ f:I→J,(A.submatrix id f).det*(B.submatrix f id).det)=
      ((Fintype.card I).factorial:ℂ)*(A*B).det := by
  classical
  simp only [Matrix.det_apply' (B.submatrix _ _),Matrix.submatrix_apply,id_eq,Finset.mul_sum]
  rw [Finset.sum_comm]
  have hs (σ:Perm I):
      (∑ f:I→J,(A.submatrix id f).det*(((sign σ:ℤ):ℂ)*∏ i,B (f (σ i)) i))=(A*B).det := by
    rw [determinant_rectangular_expand]
    let e:(I→J)≃(I→J):=Equiv.piCongrLeft' (fun _=>J) σ.symm
    apply Fintype.sum_equiv e
    intro f
    have he: ∀ i,e f i=f (σ i) := by intro i; rfl
    have hdet:(A.submatrix id (e f)).det=((sign σ:ℤ):ℂ)*(A.submatrix id f).det := by
      have hA:A.submatrix id (e f)=(A.submatrix id f).submatrix id σ := by ext i j; simp [Matrix.submatrix_apply,he]
      rw [hA,Matrix.det_permute']
    rw [hdet]
    simp only [he]
    ring
  rw [show (∑ σ:Perm I,∑ f:I→J,(A.submatrix id f).det*(((sign σ:ℤ):ℂ)*∏ i,B (f (σ i)) i))=
      ∑ _ : Perm I,(A*B).det from Finset.sum_congr rfl (fun σ _=>hs σ)]
  simp [Fintype.card_perm,nsmul_eq_mul]
#print axioms determinant_rectangular_expand
#print axioms determinant_cauchy_binet_labeled
end
end XuGap.ActualU2CauchyBinetLabeled
