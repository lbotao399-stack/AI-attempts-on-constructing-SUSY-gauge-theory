import XuGap.SingularGram

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Finset XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.OriginalMeasure.Occupied

/-!
# Full eigenspaces and intertwining at repeated squared heights
-/

variable {I : Type} [Fintype I] [DecidableEq I] {A P Q : Matrix I I ℂ} {s t : ℝ}

theorem zero_commutes (p : ZeroProjection A P) (B : Matrix I I ℂ) (h : A * B = B * A) :
    P * B = B * P := by
  obtain ⟨G,k,g⟩ := p.witness
  have l : P * B * (1-P) = 0 := by
    rw [k,← mul_assoc,mul_assoc P,← h,← mul_assoc,p.left,zero_mul,zero_mul]
  have r : (1-P) * (B * P) = 0 := by
    rw [k,g,mul_assoc,← mul_assoc A,h,mul_assoc,p.right,mul_zero,mul_zero]
  rw [mul_sub,mul_one,sub_eq_zero] at l
  rw [sub_mul,one_mul,sub_eq_zero] at r
  exact l.trans ((mul_assoc _ _ _).trans r.symm)

theorem zero_unique (p : ZeroProjection A P) (q : ZeroProjection A Q) : P = Q := by
  obtain ⟨G,k,_⟩ := q.witness
  obtain ⟨F,i,j⟩ := p.witness
  have l : P * (1-Q) = 0 := by rw [k,← mul_assoc,p.left,zero_mul]
  have r : (1-P) * Q = 0 := by rw [i,j,mul_assoc,q.right,mul_zero]
  rw [mul_sub,mul_one,sub_eq_zero] at l
  rw [sub_mul,one_mul,sub_eq_zero] at r
  exact l.trans r.symm

def IsFibre (A : Matrix I I ℂ) (s : ℝ) (P : Matrix I I ℂ) :=
  ZeroProjection (A - (s:ℂ) • 1) P

theorem IsFibre.unique (p : IsFibre A s P) (q : IsFibre A s Q) : P = Q :=
  zero_unique p q

theorem IsFibre.sq (p : IsFibre A s P) : P * P = P :=
  ZeroProjection.idempotent p

theorem IsFibre.adjoint (p : IsFibre A s P) (h : star A = A) :
    star P = P := by
  apply ZeroProjection.hermitian p
  rw [star_sub,h,star_smul,star_one,Complex.star_def,Complex.conj_ofReal]

theorem IsFibre.left (p : IsFibre A s P) : P * A = (s:ℂ) • P := by
  have h := ZeroProjection.left p
  rwa [mul_sub,Algebra.mul_smul_comm,mul_one,sub_eq_zero] at h

theorem IsFibre.right (p : IsFibre A s P) : A * P = (s:ℂ) • P := by
  have h := ZeroProjection.right p
  rwa [sub_mul,Algebra.smul_mul_assoc,one_mul,sub_eq_zero] at h

theorem IsFibre.disjoint (p : IsFibre A s P) (q : IsFibre A t Q) (h : s ≠ t) :
    P * Q = 0 := by
  have z : ((s:ℂ)-t) • (P * Q) = 0 := by
    rw [sub_smul,← Algebra.smul_mul_assoc,← p.left,mul_assoc,q.right,Algebra.mul_smul_comm,
      sub_self]
  exact (smul_eq_zero.mp z).resolve_left (sub_ne_zero.mpr (Complex.ofReal_injective.ne h))

theorem IsFibre.commutes (p : IsFibre A s P) (B : Matrix I I ℂ) (h : A * B = B * A) :
    P * B = B * P := by
  apply zero_commutes p
  rw [sub_mul,mul_sub,h,Algebra.smul_mul_assoc,Algebra.mul_smul_comm,one_mul,mul_one]

theorem IsFibre.transfers (p : IsFibre A s P) (B : Matrix I I ℂ) (h : Aᵀ * B = B * A) :
    Pᵀ * B = B * P := by
  apply ZeroProjection.transpose p
  rw [Matrix.transpose_sub,Matrix.transpose_smul,Matrix.transpose_one,sub_mul,mul_sub,
    h,Algebra.smul_mul_assoc,Algebra.mul_smul_comm,one_mul,mul_one]

#print axioms XuGap.OriginalMeasure.Occupied.zero_commutes
#print axioms XuGap.OriginalMeasure.Occupied.zero_unique
#print axioms XuGap.OriginalMeasure.Occupied.IsFibre.unique
#print axioms XuGap.OriginalMeasure.Occupied.IsFibre.sq
#print axioms XuGap.OriginalMeasure.Occupied.IsFibre.adjoint
#print axioms XuGap.OriginalMeasure.Occupied.IsFibre.left
#print axioms XuGap.OriginalMeasure.Occupied.IsFibre.right
#print axioms XuGap.OriginalMeasure.Occupied.IsFibre.disjoint
#print axioms XuGap.OriginalMeasure.Occupied.IsFibre.commutes
#print axioms XuGap.OriginalMeasure.Occupied.IsFibre.transfers

end XuGap.OriginalMeasure.Occupied
