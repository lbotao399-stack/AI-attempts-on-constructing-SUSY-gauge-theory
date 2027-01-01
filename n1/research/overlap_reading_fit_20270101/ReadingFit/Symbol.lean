import ReadingFit.Degree
import ReadingFit.Inverse

/-! A free occupied symbol in Taylor coefficients. The plus row uses its complement. Only the value at the origin enters triangular inversion. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix
namespace ReadingFit

abbrev Symbol := Multi → Matrix Spin Spin ℂ

def AtOrigin (P : Symbol) : Prop :=
  ∀ i j : Spin, P 0 i j = if i.val < 2 then 0 else if i = j then 1 else 0

def block (P : Symbol) (b : Multi) (i j : Spin) : ℂ :=
  if i.val < 2 then (if b = 0 ∧ i = j then 1 else 0) - P b i j else P b i j

theorem AtOrigin.diagonal {P : Symbol} (h : AtOrigin P) (i j : Spin) :
    block P 0 i j = if i = j then 1 else 0 := by
  by_cases e : i.val < 2 <;> simp [block,h i j,e]

def applyOrder (P : Symbol) (p : Atom) (b : Multi) :
    (Atom → ℂ) →ₗ[ℂ] ℂ :=
  ∑ i : Spin, (monomial p.1 b * block P b i p.2.1) •
    (LinearMap.proj (lowerIndex p b i))

theorem term (P : Symbol) (p : Atom) (b : Multi) (x : Atom → ℂ) :
    applyOrder P p b x =
      ∑ i : Spin, monomial p.1 b * block P b i p.2.1 * x (lowerIndex p b i) := by
  simp [applyOrder,LinearMap.sum_apply]

theorem AtOrigin.head {P : Symbol} (h : AtOrigin P) (p : Atom) (x : Atom → ℂ) :
    applyOrder P p 0 x = x p := by
  rw [term,monomial_zero]
  simp [h.diagonal,lowerIndex,ite_mul]

end ReadingFit

#print axioms ReadingFit.AtOrigin.diagonal
#print axioms ReadingFit.term
#print axioms ReadingFit.AtOrigin.head
