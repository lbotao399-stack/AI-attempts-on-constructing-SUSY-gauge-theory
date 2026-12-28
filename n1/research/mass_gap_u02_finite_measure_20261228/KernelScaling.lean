import XuGap.ExponentialAction
import XuGap.AxialTrace

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Finset XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.OriginalMeasure

/-!
# Rescaling just the kernel of a finite Hermitian matrix
-/

open scoped Matrix.L2OpNorm
open NormedSpace
variable {I : Type} [Fintype I] [DecidableEq I] {H P : Matrix I I ℂ}

theorem ZeroProjection.hermitian (p : ZeroProjection H P) (h : star H = H) :
    star P = P := by
  obtain ⟨G,t,_⟩ := p.witness
  have l : star P * H = 0 := by
    simpa only [star_mul,h,star_zero] using congrArg star p.right
  have r : star P * (1-P) = 0 := by rw [t,← mul_assoc,l,zero_mul]
  rw [mul_sub,mul_one,sub_eq_zero] at r
  exact r.trans (by simpa only [star_star,star_mul] using (congrArg star r).symm)

theorem ZeroProjection.transpose (p : ZeroProjection H P) (B : Matrix I I ℂ)
    (h : Hᵀ * B = B * H) : Pᵀ * B = B * P := by
  obtain ⟨G,t,_⟩ := p.witness
  have l : Pᵀ * B * (1-P) = 0 := by
    rw [t,← mul_assoc,mul_assoc Pᵀ,← h,← mul_assoc,← Matrix.transpose_mul,p.right,
      Matrix.transpose_zero,zero_mul,zero_mul]
  have r : (1-P)ᵀ * (B * P) = 0 := by
    rw [t,Matrix.transpose_mul,mul_assoc,← mul_assoc Hᵀ,h,mul_assoc,p.right,mul_zero,mul_zero]
  rw [mul_sub,mul_one,sub_eq_zero] at l
  rw [Matrix.transpose_sub,Matrix.transpose_one,sub_mul,one_mul,sub_eq_zero] at r
  exact l.trans ((mul_assoc _ _ _).trans r.symm)

def dilation (P : Matrix I I ℂ) (t : ℂ) := 1 + (t-1) • P

theorem exp_dilation (e : P*P = P) (c : ℂ) :
    exp ℂ (c • P) = dilation P (Complex.exp c) := by
  have a : SemiconjBy P (c • (1:Matrix I I ℂ)) (c • P) := by
    change P * (c • 1) = (c • P) * P
    rw [Algebra.mul_smul_comm,Algebra.smul_mul_assoc,mul_one,e]
  have b : SemiconjBy (1-P) 0 (c • P) := by
    change (1-P) * 0 = (c • P) * (1-P)
    rw [mul_zero,Algebra.smul_mul_assoc,mul_sub,mul_one,e,sub_self,smul_zero]
  have s : exp ℂ (c • (1:Matrix I I ℂ)) = Complex.exp c • (1:Matrix I I ℂ) := by
    rw [← Algebra.algebraMap_eq_smul_one,← algebraMap_exp_comm,
      Algebra.algebraMap_eq_smul_one,Complex.exp_eq_exp_ℂ]
  have eq := congrArg (fun M : Matrix I I ℂ => exp ℂ (c • P) * M)
    (show (1-P) + P = 1 from sub_add_cancel _ _)
  dsimp only at eq
  rw [mul_add,← intertwine_exp _ _ _ b,← intertwine_exp _ _ _ a,s,exp_zero,mul_one,
    mul_one,Algebra.mul_smul_comm,mul_one] at eq
  rw [← eq,dilation,sub_smul,one_smul]
  abel

theorem ZeroProjection.determinant (p : ZeroProjection H P) (h : star H = H)
    {k : ℕ} (hk : P.trace = (k:ℂ)) (t : ℂ) (ht : t ≠ 0) :
    (dilation P t).det = t^k := by
  have d := hermitian_exp_det P (p.hermitian h) (Complex.log t)
  rw [exp_dilation p.idempotent,Complex.exp_log ht,hk,mul_comm,Complex.exp_nat_mul,
    Complex.exp_log ht] at d
  exact d

#print axioms XuGap.OriginalMeasure.ZeroProjection.hermitian
#print axioms XuGap.OriginalMeasure.ZeroProjection.transpose
#print axioms XuGap.OriginalMeasure.exp_dilation
#print axioms XuGap.OriginalMeasure.ZeroProjection.determinant

end XuGap.OriginalMeasure
