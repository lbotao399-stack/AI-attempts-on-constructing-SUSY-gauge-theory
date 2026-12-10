import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/- Abstract projection algebra, Frobenius split, degree counts and rate bounds.
The SU(2) harmonic analysis and physical trace are not mechanized here. -/
namespace CoherentSquare122


theorem no_low_defect {R : Type*} [Ring R] {P N F E : R}
    (kept : P*(F*E)=F*E) :
    (1-P)*((N+F)*E)=(1-P)*(N*E) := by
  have hz : (1-P)*(F*E)=0 := by rw [sub_mul,one_mul,kept,sub_self]
  rw [add_mul,mul_add,hz,add_zero]

/-- Gram compression: x=a*, y=b*, P=P*=P², Pa=a,
a* b=b* a=0 in the vector-of-entries Hilbert sum. -/
theorem high_gram {R : Type*} [Ring R] (P a b x y : R)
    (ha : P*a=a) (hx : x*P=x) (hab : x*b=0) (hba : y*a=0) :
    (x+y)*P*(a+b)=x*a+y*P*b := by
  calc (x+y)*P*(a+b) = (x*P)*(a+b)+y*(P*a)+(y*P)*b := by noncomm_ring
       _ = x*a+y*P*b := by rw [hx,ha,mul_add,hab,add_zero,hba,add_zero]

theorem dimension_cubic (n : ℕ) :
    6*(∑ i ∈ Finset.range n, (i+1)^2) = n*(n+1)*(2*n+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ,Nat.mul_add,ih]
    ring

theorem band_gap (d q j i : ℤ) (h : j≥d-1) (hi : i≤q) : j-i≥d-1-q := by omega
theorem orientation_tail (J : ℚ) (hj : 1 ≤ J) :
    2/(J*(2*J-1)*(2*J+1)) ≤ 1/(J^3) := by
  have hp : 0 < J := by linarith
  have hm : 0 < 2*J-1 := by linarith
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_nonneg (show 0≤J by linarith) (show 0≤J^2-1 by nlinarith)]
theorem thermal_mark_cost (b q : ℚ) (hb : 0 < b) :
    -(q/(2*b))*q+b*(q/(2*b))^2=-(q^2)/(4*b) := by
  field_simp; ring
theorem hs_interference (a b d : ℝ) (h : |a-b|≤d) (h' : a+b≤4) (hn : 0≤a+b)
    (hd : 0≤d) : |a^2-b^2|≤4*d := by
  calc |a^2-b^2| = |a-b| *(a+b) := by rw [show a^2-b^2=(a-b)*(a+b) by ring,abs_mul,abs_of_nonneg hn]
       _ ≤ d*4 := mul_le_mul h h' hn hd
       _ = 4*d := mul_comm _ _

#print axioms no_low_defect
#print axioms high_gram
#print axioms dimension_cubic
#print axioms band_gap
#print axioms orientation_tail
#print axioms thermal_mark_cost
#print axioms hs_interference
end CoherentSquare122
