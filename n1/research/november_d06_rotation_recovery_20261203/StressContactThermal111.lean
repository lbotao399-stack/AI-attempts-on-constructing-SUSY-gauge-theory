import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

/-! Finite algebra of the compatible affine stress and shell/contact prices.
The native Haar/Berezin, powered kernel, and Maxwell arguments are in the note. -/
namespace D06.StressContactThermal111
open scoped BigOperators

theorem twoSkewAnticommutator {R : Type*} [Ring R] (C : R→R)
    (hadd : ∀ x y, C (x+y)=C x+C y) (hmul : ∀ x y, C (x*y)=C y*C x)
    (a b : R) (ha : C a= -a) (hb : C b= -b) :
    C (a*b+b*a)=a*b+b*a := by
  rw [hadd,hmul,hmul,ha,hb]
  simp [add_comm]

theorem orthogonalTraceDifference (n trace normSq : ℝ)
    (h : normSq=2*n-2*trace) :
    trace-n= -normSq/2 := by linarith

theorem contactSixthPrice (a b : ℝ) (ha : a≠0) :
    a^6*b^12/a^4=a^2*b^12 := by field_simp

theorem evenFilterOrder (k : ℕ) (hk : 3≤k) :
    6≤2*k ∧ 2≤2*k-4 := by omega

theorem oddFilterPrice (a b : ℝ) (ha : a≠0) :
    a^6*b^13/a^4=a^2*b^13 := by field_simp

theorem tracedFirstBornShell : (4:ℚ)-6+3/2= -1/2 := by norm_num
theorem untracedFirstBornShell : (4:ℚ)-6+3/4= -5/4 := by norm_num
theorem derivativeLoopTotal (l : ℕ) (hl : l≤2) :
    (3+l)+(3+(2-l))=8 := by omega

theorem polynomialMoments {ι κ : Type*} (s : Finset ι) (t : Finset κ)
    (c : ι→ℝ) (d : κ→ℝ) (g : ι→κ→ℝ)
    (h : ∀ j∈t, ∑ i∈s,c i*g i j=0) :
    ∑ i∈s,c i*(∑ j∈t,d j*g i j)=0 := by
  calc
    _ = ∑ i∈s,∑ j∈t,d j*(c i*g i j) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      ring
    _ = ∑ j∈t,∑ i∈s,d j*(c i*g i j) := Finset.sum_comm
    _ = 0 := by
      apply Finset.sum_eq_zero
      intro j hj
      rw [← Finset.mul_sum,h j hj,mul_zero]

#print axioms twoSkewAnticommutator
#print axioms orthogonalTraceDifference
#print axioms contactSixthPrice
#print axioms evenFilterOrder
#print axioms oddFilterPrice
#print axioms tracedFirstBornShell
#print axioms untracedFirstBornShell
#print axioms derivativeLoopTotal
#print axioms polynomialMoments
end D06.StressContactThermal111
