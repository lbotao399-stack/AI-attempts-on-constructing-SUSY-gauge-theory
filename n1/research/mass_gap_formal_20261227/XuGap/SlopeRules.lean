import XuGap.LeftSlope
import Mathlib.Analysis.Complex.RealDeriv

/-!
# Products of spin components and their conjugates
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap

variable {f g : ℂ → ℂ} {a b : ℂ}

theorem LeftSlope.of_deriv (h : HasDerivAt f a 0) : LeftSlope f a := by
  refine ⟨0,fun c => ?_⟩
  have k : HasDerivAt f a (c * (0:ℂ)) := by simpa
  have l := k.comp (h := fun z => c*z) 0 ((hasDerivAt_id' _).const_mul c)
  simp only [mul_one] at l
  rw [zero_mul,add_zero]
  exact (show HasDerivAt (fun z => f (c*z)) (a*c) ((0:ℝ):ℂ) by simpa using l).comp_ofReal

theorem LeftSlope.of_conjugate (h : HasDerivAt f a 0) :
    LeftSlope (fun z => conj (f z)) 0 := by
  refine ⟨conj a,fun c => ?_⟩
  have k : HasDerivAt f a (c * (0:ℂ)) := by simpa
  have l := k.comp (h := fun z => c*z) 0 ((hasDerivAt_id' _).const_mul c)
  have b : HasDerivAt (fun z => f (c*z)) (a*c) ((0:ℝ):ℂ) := by simpa using l
  rw [zero_mul,zero_add,← map_mul]
  exact Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 b.comp_ofReal

theorem LeftSlope.pow (h : LeftSlope f a) (n : ℕ) :
    LeftSlope (fun z => f z ^ n) (n * f 0 ^ (n-1) * a) := by
  induction n with
  | zero => simpa using LeftSlope.const 1
  | succ n ih =>
    simp_rw [pow_succ _ n]
    convert ih.mul h using 1
    cases n with
    | zero => simp
    | succ n =>
      simp only [Nat.succ_sub_one,Nat.cast_succ,pow_succ]
      ring

theorem LeftSlope.sum {ι : Type*} (s : Finset ι) {F : ι → ℂ → ℂ} {A : ι → ℂ}
    (h : ∀ i, LeftSlope (F i) (A i)) :
    LeftSlope (fun z => ∑ i ∈ s, F i z) (∑ i ∈ s, A i) := by
  induction s using Finset.induction_on with
  | empty => simpa using LeftSlope.const 0
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i).add ih

#print axioms XuGap.LeftSlope.of_deriv
#print axioms XuGap.LeftSlope.of_conjugate
#print axioms XuGap.LeftSlope.pow
#print axioms XuGap.LeftSlope.sum

end XuGap
