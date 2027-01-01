import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-! Global crude row bound for original physical defect when local weak
receipts are absent.  No weak field or Gram cancellation is assumed. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open scoped Matrix BigOperators
open Matrix
variable {F C K:Type} [Fintype F] [Fintype C] [Fintype K] [DecidableEq C]

theorem actualOldNativeAbsGramRow432 {I:Type} [Fintype I]
    (M:Matrix I C ℝ)(q:C):
    (∑j:C,|((Mᵀ*M:Matrix C C ℝ)) q j|)
     ≤ ∑p:I, |M p q| *(∑j:C,|M p j|) := by
  calc
    _ ≤ ∑j:C,∑p:I,|M p q * M p j| := by
      apply Finset.sum_le_sum; intro j hj
      simpa [Matrix.mul_apply,Matrix.transpose_apply] using
        (Finset.abs_sum_le_sum_abs (fun p:I=>M p q * M p j) Finset.univ)
    _ = ∑p:I,∑j:C,|M p q * M p j| := Finset.sum_comm
    _ = _ := by
      simp only [abs_mul,Finset.mul_sum]

theorem actualOldNativeStrongDefectRowPrice432
    (M:Matrix F C ℝ)(N:Matrix K C ℝ)(q:C):
    (∑j:C,|((1-Mᵀ*M-Nᵀ*N:Matrix C C ℝ)) q j|)≤
    1+(∑p:F,|M p q| *(∑j:C,|M p j|))+(∑p:K,|N p q| *(∑j:C,|N p j|)) := by
  have h1: (∑j:C,|(1:Matrix C C ℝ) q j|)=1 := by
    simp only [Matrix.one_apply, apply_ite abs, abs_one, abs_zero]
    simp
  have hpoint (j:C):
      |((1-Mᵀ*M-Nᵀ*N:Matrix C C ℝ)) q j|≤
      |(1:Matrix C C ℝ) q j|+|((Mᵀ*M:Matrix C C ℝ)) q j|+|((Nᵀ*N:Matrix C C ℝ)) q j| := by
    simp only [Matrix.sub_apply]
    exact (abs_sub _ _).trans (add_le_add (abs_sub _ _) le_rfl)
  have hsum:=Finset.sum_le_sum (s:=Finset.univ) (fun j _=>hpoint j)
  simp only [Finset.sum_add_distrib,h1] at hsum
  have hM:=actualOldNativeAbsGramRow432 M q
  have hN:=actualOldNativeAbsGramRow432 N q
  linarith

theorem actualOldNativeStrongDefectCap432
    (M:Matrix F C ℝ)(N:Matrix K C ℝ)(q:C)
    (CM RM CN RN:ℝ)(hRM:0≤RM)(hRN:0≤RN)
    (hCM:(∑p:F,|M p q|)≤CM)(hCN:(∑p:K,|N p q|)≤CN)
    (hR:∀p:F,(∑j:C,|M p j|)≤RM)(hS:∀p:K,(∑j:C,|N p j|)≤RN):
    (∑j:C,|((1-Mᵀ*M-Nᵀ*N:Matrix C C ℝ)) q j|)≤1+CM*RM+CN*RN := by
  have hm : (∑p:F,|M p q| *(∑j:C,|M p j|))≤CM*RM := by
    calc
      _≤∑p:F,|M p q| *RM:=Finset.sum_le_sum fun p _=>mul_le_mul_of_nonneg_left (hR p) (abs_nonneg _)
      _=(∑p:F,|M p q|)*RM:=by rw [Finset.sum_mul]
      _≤_:=mul_le_mul_of_nonneg_right hCM hRM
  have hn : (∑p:K,|N p q| *(∑j:C,|N p j|))≤CN*RN := by
    calc
      _≤∑p:K,|N p q| *RN:=Finset.sum_le_sum fun p _=>mul_le_mul_of_nonneg_left (hS p) (abs_nonneg _)
      _=(∑p:K,|N p q|)*RN:=by rw [Finset.sum_mul]
      _≤_:=mul_le_mul_of_nonneg_right hCN hRN
  have h:=actualOldNativeStrongDefectRowPrice432 M N q
  linarith

theorem actualOldNativeStrongSplitDefectCap432 {B:Type}[Fintype B]
    (M:Matrix (F⊕B) C ℝ)(N:Matrix K C ℝ)(q:C)
    (Cf Rf Cn Rn Ck Rk:ℝ)(hRf:0≤Rf)(hRn:0≤Rn)(hRk:0≤Rk)
    (hCf:(∑p:F,|M (.inl p) q|)≤Cf)
    (hCn:(∑p:B,|M (.inr p) q|)≤Cn)(hCk:(∑p:K,|N p q|)≤Ck)
    (hF:∀p:F,(∑j:C,|M (.inl p) j|)≤Rf)
    (hB:∀p:B,(∑j:C,|M (.inr p) j|)≤Rn)
    (hK:∀p:K,(∑j:C,|N p j|)≤Rk):
    (∑j:C,|((1-Mᵀ*M-Nᵀ*N:Matrix C C ℝ)) q j|)≤1+Cf*Rf+Cn*Rn+Ck*Rk := by
  have hf : (∑p:F,|M (.inl p) q| *(∑j:C,|M (.inl p) j|))≤Cf*Rf := by
    calc
      _≤∑p:F,|M (.inl p) q| *Rf:=Finset.sum_le_sum fun p _=>mul_le_mul_of_nonneg_left (hF p) (abs_nonneg _)
      _=(∑p:F,|M (.inl p) q|)*Rf:=by rw [Finset.sum_mul]
      _≤_:=mul_le_mul_of_nonneg_right hCf hRf
  have hn : (∑p:B,|M (.inr p) q| *(∑j:C,|M (.inr p) j|))≤Cn*Rn := by
    calc
      _≤∑p:B,|M (.inr p) q| *Rn:=Finset.sum_le_sum fun p _=>mul_le_mul_of_nonneg_left (hB p) (abs_nonneg _)
      _=(∑p:B,|M (.inr p) q|)*Rn:=by rw [Finset.sum_mul]
      _≤_:=mul_le_mul_of_nonneg_right hCn hRn
  have hk : (∑p:K,|N p q| *(∑j:C,|N p j|))≤Ck*Rk := by
    calc
      _≤∑p:K,|N p q| *Rk:=Finset.sum_le_sum fun p _=>mul_le_mul_of_nonneg_left (hK p) (abs_nonneg _)
      _=(∑p:K,|N p q|)*Rk:=by rw [Finset.sum_mul]
      _≤_:=mul_le_mul_of_nonneg_right hCk hRk
  have h:=actualOldNativeStrongDefectRowPrice432 M N q
  rw [Fintype.sum_sum_type] at h
  linarith

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeStrongDefectCap432

#print axioms Step17Source.Occupied.Marked.actualOldNativeStrongSplitDefectCap432
