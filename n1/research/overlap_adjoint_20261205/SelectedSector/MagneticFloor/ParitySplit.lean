import Mathlib

/-! Split an operator according to commutation with a fixed
parity involution. The formulas do not assume a basis. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped BigOperators ComplexConjugate
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000
variable {A : Type*} [Ring A] [Algebra ℝ A] (d : A)

def stripe (p : Bool) : Submodule ℝ A where
  carrier := {x | d*x = if p then -(x*d) else x*d}
  add_mem' := by
    intro x y a b
    simp only [mem_setOf_eq] at *
    rw [mul_add,a,b,add_mul]
    split <;> abel
  zero_mem' := by simp
  smul_mem' := by
    intro r x h
    simp only [mem_setOf_eq] at *
    rw [mul_smul_comm,smul_mul_assoc,h]
    split <;> simp

theorem stripe_one : (1:A) ∈ stripe d false := by
  change d*1=1*d
  simp

theorem stripe_product {p q : Bool} {x y : A} (hx : x ∈ stripe d p) (hy : y ∈ stripe d q) :
    x*y ∈ stripe d (xor p q) := by
  change d*x = if p then -(x*d) else x*d at hx
  change d*y = if q then -(y*d) else y*d at hy
  change d*(x*y) = if xor p q then -(x*y*d) else x*y*d
  rw [← mul_assoc,hx]
  cases p <;> cases q <;> simp [neg_mul,mul_assoc,hy]

theorem stripe_split (hd : d*d = 1) (x : A) :
    ∃ e ∈ stripe d false, ∃ o ∈ stripe d true, x = e+o := by
  have a : d*(d*x*d) = x*d := by rw [← mul_assoc,← mul_assoc,hd,one_mul]
  have b : d*x*d*d = d*x := by rw [mul_assoc,hd,mul_one]
  refine ⟨(2:ℝ)⁻¹ • (x + d*x*d),?_,(2:ℝ)⁻¹ • (x - d*x*d),?_,?_⟩
  · change d*_ = _*d
    rw [mul_smul_comm,smul_mul_assoc,mul_add,add_mul,a,b,add_comm]
  · change d*_ = -(_*d)
    rw [mul_smul_comm,smul_mul_assoc,mul_sub,sub_mul,a,b,← smul_neg,neg_sub]
  · rw [← smul_add,show x+d*x*d+(x-d*x*d)=x+x by abel,← two_smul ℝ,
      inv_smul_smul₀ (by norm_num : (2:ℝ) ≠ 0)]

#print axioms XuGap.SelectedSector.stripe
#print axioms XuGap.SelectedSector.stripe_one
#print axioms XuGap.SelectedSector.stripe_product
#print axioms XuGap.SelectedSector.stripe_split
end XuGap.SelectedSector
