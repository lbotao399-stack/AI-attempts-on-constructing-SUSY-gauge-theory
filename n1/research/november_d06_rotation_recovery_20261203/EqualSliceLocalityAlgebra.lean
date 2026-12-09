import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! Finite and scalar bookkeeping for the original equal-slice relative jet.
This does not formalize the gauge transfer, Schatten trace bounds, CAR norm
bound, or the cutoff-uniform Neumann series. -/
namespace D06EqualSliceLocality
open Finset

/-- All patterns of collisions between four labels assigned to tensor slots.
Bit weights refer to (12,13,14,23,24,34), hence this is independent of slot
dimension. The 15 masks correspond bijectively to the 15 set partitions,
and the values in the list are pairwise distinct. -/
theorem fourSlotPartition {α : Type*} [DecidableEq α] (a b c d : α) :
    ((if a=b then 1 else 0)+(if a=c then 2 else 0)+(if a=d then 4 else 0)+
     (if b=c then 8 else 0)+(if b=d then 16 else 0)+(if c=d then 32 else 0):ℕ)
      ∈ ([0,1,2,4,8,16,32,33,18,12,11,21,38,56,63] : List ℕ) := by
  by_cases hab : a=b <;> by_cases hac : a=c <;> by_cases had : a=d <;>
    by_cases hbc : b=c <;> by_cases hbd : b=d <;> by_cases hcd : c=d <;>
    simp_all

/-- In arbitrary noncommuting algebra, subtracting reversed products cancels
the symmetric mixed jet, leaving exactly the ordered contact commutator.
The supplied identities are the native two-label exterior expansions. -/
theorem contactCommutator {R : Type*} [Ring R] (A B J K L : R)
    (hab : A*B = J+K) (hba : B*A = J+L) :
    A*B-B*A = K-L := by rw [hab,hba]; abel

/-- Symmetrized Hessian equals the symmetrized transfer covariance minus the
uncentered contact. Applies in the thermal state after the two expansions. -/
theorem centeredContact (ab ba j k l ma mb : ℝ)
    (hab : ab=j+k) (hba : ba=j+l) :
    j-ma*mb = ((ab-ma*mb)+(ba-ma*mb))/2 - (k+l)/2 := by linarith

/-- Separated labels: any nonsingleton block has at least one chain edge.
Nonnegative other lengths cannot cancel the selected distance. -/
theorem separatedChain {I : Type*} (S : Finset I) (d : I → ℝ) (D c C : ℝ)
    (hc : 0 ≤ c) (hC : 0 ≤ C) (hd : ∀ i ∈ S, 0 ≤ d i)
    (i : I) (hi : i ∈ S) (hD : D ≤ d i) :
    C * Real.exp (-c*(∑ j ∈ S, d j)) ≤ C * Real.exp (-c*D) := by
  apply mul_le_mul_of_nonneg_left _ hC
  apply Real.exp_le_exp.mpr
  have hsum : d i ≤ ∑ j ∈ S, d j := Finset.single_le_sum hd hi
  exact mul_le_mul_of_nonpos_left (hD.trans hsum) (neg_nonpos.mpr hc)

/-- True two arcs are needed for the centered cosh cancellation. -/
theorem strictPairCosh (N t h : ℝ) :
    Real.exp (-(t*h))+Real.exp (-((N-t)*h)) =
      2*Real.exp (-(N*h/2))*Real.cosh ((N/2-t)*h) := by
  rw [Real.cosh_eq]
  have e1 : -(t*h) = -(N*h/2)+(N/2-t)*h := by ring
  have e2 : -((N-t)*h) = -(N*h/2)-((N/2-t)*h) := by ring
  rw [e1,e2,sub_eq_add_neg (-(N*h/2)),Real.exp_add,Real.exp_add]
  ring

theorem centeredPairCosh (N t h : ℝ) :
    Real.exp (-(t*h))+Real.exp (-((N-t)*h))-2*Real.exp (-(N*h/2)) =
      2*Real.exp (-(N*h/2))*(Real.cosh ((N/2-t)*h)-1) := by
  rw [strictPairCosh]; ring

/-- Positivity and a quadratic bound on the actual centered thermal pair.
For t at or before the midpoint set d=(N/2-t)*h. A stable exact expression
is exp(-t*h)*(1-exp(-d))^2. No Taylor remainder assumption is needed. -/
theorem centeredPairLeftBound (N t h : ℝ) (ht : 0 ≤ t) (hmid : t ≤ N/2)
    (hh : 0 ≤ h) :
    0 ≤ Real.exp (-(t*h))+Real.exp (-((N-t)*h))-2*Real.exp (-(N*h/2)) ∧
    Real.exp (-(t*h))+Real.exp (-((N-t)*h))-2*Real.exp (-(N*h/2)) ≤
      (N*h/2)^2 := by
  let d := (N/2-t)*h
  have hd : 0 ≤ d := mul_nonneg (by linarith) hh
  have hmax : d ≤ N*h/2 := by dsimp [d]; nlinarith only [mul_nonneg ht hh]
  have h1 : -((N-t)*h) = -(t*h)+(-d)+(-d) := by dsimp [d]; ring
  have h2 : -(N*h/2) = -(t*h)+(-d) := by dsimp [d]; ring
  have hid : Real.exp (-(t*h))+Real.exp (-((N-t)*h))-2*Real.exp (-(N*h/2)) =
      Real.exp (-(t*h))*(1-Real.exp (-d))^2 := by
    rw [h1,h2,Real.exp_add,Real.exp_add]
    ring
  have hex : Real.exp (-d) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hd)
  have hdiff : 1-Real.exp (-d) ≤ d := by linarith only [Real.add_one_le_exp (-d)]
  have hsq : (1-Real.exp (-d))^2 ≤ (N*h/2)^2 :=
    pow_le_pow_left₀ (sub_nonneg.mpr hex) (hdiff.trans hmax) 2
  rw [hid]
  constructor
  · positivity
  · calc
      _ ≤ 1*(1-Real.exp (-d))^2 := mul_le_mul_of_nonneg_right
          (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg ht hh))) (sq_nonneg _)
      _ ≤ _ := by simpa using hsq

/-- Reflection covers the second half of the true clock. -/
theorem centeredPairBound (N t h : ℝ) (ht : 0 ≤ t) (ht' : t ≤ N) (hh : 0 ≤ h) :
    0 ≤ Real.exp (-(t*h))+Real.exp (-((N-t)*h))-2*Real.exp (-(N*h/2)) ∧
    Real.exp (-(t*h))+Real.exp (-((N-t)*h))-2*Real.exp (-(N*h/2)) ≤
      (N*h/2)^2 := by
  by_cases hm : t ≤ N/2
  · exact centeredPairLeftBound N t h ht hm hh
  · have hp := centeredPairLeftBound N (N-t) h (by linarith) (by linarith) hh
    rw [show N-(N-t)=t by ring, add_comm (Real.exp (-((N-t)*h)))] at hp
    exact hp

/-- Zeroth spectral mass on k=0 scales H+N^-1. In the H<=c/N
region the N^-1 term cannot be discarded. -/
theorem thermalFloor (N H c : ℝ) (hN : 0 < N) (hH : H ≤ c/N) :
    (H+1/N)/N^3 ≤ (c+1)/N^4 := by
  apply (div_le_iff₀ (by positivity : 0 < N^3)).2
  calc
    _ ≤ c/N+1/N := by linarith
    _ = (c+1)/N^4*N^3 := by field_simp

/-- Contact support is one spatial slice: a^-2 times the fourth vanishing
jet is a^2, with no temporal volume factor. -/
theorem contactPrice (a d : ℝ) (ha : a ≠ 0) :
    (1/a^2)*(a*d)^4=a^2*d^4 := by field_simp

/-- Physical a^-6, local measure N^-4, centered pair (NH)^2. -/
theorem centeredPairPrice (a N H B : ℝ) (ha : a ≠ 0) (hN : N ≠ 0) :
    (1/a^6)*(B/N^4)*(N*H)^2 = B*H^2/(a^6*N^2) := by field_simp

theorem fixedPPrice (a P H B : ℝ) (ha : a ≠ 0) (hP : P ≠ 0) :
    B*H^2/(a^6*(P/a)^2)=B*H^2/(P^2*a^4) := by field_simp

theorem softExponent (eps : ℚ) (he : 0 < eps) :
    2*(2+eps)-4=2*eps ∧ (1/3:ℚ)+2*(-1/6-eps) = -2*eps ∧ 2*eps>0 := by
  constructor
  · ring
  constructor
  · ring
  · linarith

#print axioms fourSlotPartition
#print axioms contactCommutator
#print axioms centeredContact
#print axioms separatedChain
#print axioms strictPairCosh
#print axioms centeredPairCosh
#print axioms centeredPairLeftBound
#print axioms centeredPairBound
#print axioms thermalFloor
#print axioms contactPrice
#print axioms centeredPairPrice
#print axioms fixedPPrice
#print axioms softExponent
end D06EqualSliceLocality
