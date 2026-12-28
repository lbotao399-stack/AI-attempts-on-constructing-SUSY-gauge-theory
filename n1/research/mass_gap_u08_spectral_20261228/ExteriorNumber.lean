import XuGap.KernelLimit

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Finset XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.OriginalMeasure.Occupied

/-!
# Exterior number operator attached to an arbitrary one-body matrix

The right contraction and right insertion fix the sign. This
calculation is algebraic and needs neither positivity nor a frame.
-/

variable {I : Type} [Fintype I] [DecidableEq I]

def numberRead (P : Matrix I I ℂ) (a : Bra I) :=
  ∑ i, raw (unitRow i) (remove (P.col i) a)

variable (P : Matrix I I ℂ) (x : Test I) (a : Bra I)

theorem number_empty : numberRead P 1 = 0 := by
  simp [numberRead,remove_empty]

theorem number_first :
    (∑ i, (P.col i ⬝ᵥ x) • raw (unitRow i) a) = raw (x ᵥ* P) a := by
  conv_rhs => rw [← unit_expand (x ᵥ* P)]
  simp only [map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply]
  apply sum_congr rfl
  intro i _
  rw [dotProduct_comm]
  rfl

theorem number_raw :
    numberRead P (raw x a) = raw (x ᵥ* P) a + raw x (numberRead P a) := by
  unfold numberRead
  simp only [remove_raw,map_sub,map_smul,raw_anti x,sub_neg_eq_add,sum_add_distrib,map_sum]
  rw [number_first]

theorem number_parity : numberRead P (parity a) = parity (numberRead P a) := by
  simp only [numberRead,map_sum,parity_raw,parity_remove,map_neg,neg_neg]

theorem number_prepend :
    numberRead P (gen x * a) = gen (x ᵥ* P) * a + gen x * numberRead P a := by
  rw [prepend,number_raw,number_parity,prepend,prepend]

#print axioms XuGap.OriginalMeasure.Occupied.number_empty
#print axioms XuGap.OriginalMeasure.Occupied.number_first
#print axioms XuGap.OriginalMeasure.Occupied.number_raw
#print axioms XuGap.OriginalMeasure.Occupied.number_parity
#print axioms XuGap.OriginalMeasure.Occupied.number_prepend

end XuGap.OriginalMeasure.Occupied
