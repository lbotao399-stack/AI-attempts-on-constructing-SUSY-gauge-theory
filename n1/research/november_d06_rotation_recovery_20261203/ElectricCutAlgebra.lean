import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! R98. Finite identities for the electric cut. This does not formalize the
physical transfer construction, the SU(2) Peter–Weyl theorem or any continuum bound. -/
namespace D06Electric
open scoped BigOperators
variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]

/-- No commutation of the projection with the insertion or thermal state. -/
theorem compressionSplit {R : Type*} [Ring R] (A P : R) :
    A - P*A*P = (1-P)*A + P*A*(1-P) := by noncomm_ring

theorem twoSquares (a b : F) : (a+b)^2 ≤ 2*a^2+2*b^2 := by
  nlinarith [sq_nonneg (a-b)]

omit [LinearOrder F] [IsStrictOrderedRing F] in
/-- The Fourier sandwich is a coefficient identity; division is only scalar. -/
theorem electricSandwich (h d j : F) (hk : h*h*d=j) : h*d*h=j := by
  calc _ = h*h*d := by ring
       _ = j := hk

theorem traceDeficit {ι : Type*} (s : Finset ι) (v d p : ι → F)
    (hv : ∀ i ∈ s, 0 ≤ v i) (hd : ∀ i ∈ s, d i ≤ p i) :
    ∑ i ∈ s, (1-p i)*v i ≤ ∑ i ∈ s, (1-d i)*v i := by
  apply Finset.sum_le_sum
  intro i hi
  exact mul_le_mul_of_nonneg_right (by linarith [hd i hi]) (hv i hi)

/-- Product of configuration-space ratios, separate from Fourier-space order. -/
theorem productDeficit {ι : Type*} [DecidableEq ι] (s : Finset ι) (r : ι → F)
    (hr : ∀ i, 0 ≤ r i) (hu : ∀ i, r i ≤ 1) :
    1 - ∏ i ∈ s, r i ≤ ∑ i ∈ s, (1-r i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    have hp : ∏ j ∈ s, r j ≤ 1 := Finset.prod_le_one₀ (fun j _ => hr j) (fun j _ => hu j)
    nlinarith [mul_nonneg (sub_nonneg.mpr (hu i)) (sub_nonneg.mpr hp)]

omit [LinearOrder F] [IsStrictOrderedRing F] in
/-- Scalar normalization identity also valid for signed integrals. -/
theorem normalizedDifference (z n a : F) (hz : z ≠ 0) :
    (n/z - a)*z = (n-a) - a*(z-1) := by
  rw [sub_mul,div_mul_cancel₀ n hz]; ring

/-- In spin j=n/2 the weights with m≥j/2 are k=0 through floor(n/4)
when expressed as m=j-k. At least a quarter of all weights qualify. -/
theorem quarterWeights (n : ℕ) : n+1 ≤ 4*(n/4+1) := by omega

theorem quarterThreshold (n k : ℕ) (hk : k ≤ n/4) : 4*k ≤ n := by omega

/-- Uniform weight second moment from an exact antiderivative for the
doubled magnetic weights 2k-n. Includes half-odd spins without rounding. -/
theorem magneticPartial (n : F) (k : ℕ) :
    ∑ i ∈ Finset.range k, (2*(i:F)-n)^2 =
      (2/3:F)*k*(k-1)*(2*k-1) - 2*n*k*(k-1) + n^2*k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]; push_cast; ring

theorem magneticCasimir (n : ℕ) :
    12 * (∑ k ∈ Finset.range (n+1), ((k:F) - n/2)^2) =
       ((n:F)+1)*n*(n+2) := by
  have h := magneticPartial (n:F) (n+1)
  have hs : (∑ k ∈ Finset.range (n+1), (2*(k:F)-(n:F))^2) =
      4 * (∑ k ∈ Finset.range (n+1), ((k:F)-(n:F)/2)^2) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    ring
  rw [hs] at h; push_cast at h; linarith only [h]

/-- Window weights combine the indicator and p_i. The two distinct bounds are
needed: the Q A term uses the row mass and the P A Q term the column mass.
The row/column square budgets are explicit hypotheses (operator norm step). -/
theorem windowCompression {ι : Type*} (s : Finset ι)
    (p q : ι → F) (w u v : ι → ι → F) (L K : F)
    (hp : ∀ i ∈ s, 0 ≤ p i) (hL : 0 ≤ L)
    (hw : ∀ j ∈ s, ∀ i ∈ s, 0 ≤ w j i)
    (hwrow : ∀ j ∈ s, ∀ i ∈ s, w j i ≤ L*p j)
    (hwcol : ∀ j ∈ s, ∀ i ∈ s, w j i ≤ p i)
    (hu : ∀ j ∈ s, ∑ i ∈ s, (u j i)^2 ≤ K*q j)
    (hv : ∀ i ∈ s, ∑ j ∈ s, (v j i)^2 ≤ K*q i) :
    ∑ j ∈ s, ∑ i ∈ s, w j i*(u j i+v j i)^2 ≤
      2*(1+L)*K * ∑ i ∈ s, p i*q i := by
  have row : (∑ j ∈ s, ∑ i ∈ s, w j i*(u j i)^2) ≤ (L*K)* ∑ j ∈ s, p j*q j := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j hj
    calc
      _ ≤ ∑ i ∈ s, (L*p j)*(u j i)^2 := Finset.sum_le_sum fun i hi =>
        mul_le_mul_of_nonneg_right (hwrow j hj i hi) (sq_nonneg _)
      _ = (L*p j)*(∑ i ∈ s, (u j i)^2) := (Finset.mul_sum ..).symm
      _ ≤ (L*p j)*(K*q j) := mul_le_mul_of_nonneg_left (hu j hj) (mul_nonneg hL (hp j hj))
      _ = _ := by ring
  have col : (∑ j ∈ s, ∑ i ∈ s, w j i*(v j i)^2) ≤ K* ∑ i ∈ s, p i*q i := by
    rw [Finset.sum_comm,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    calc
      _ ≤ ∑ j ∈ s, (p i)*(v j i)^2 := Finset.sum_le_sum fun j hj =>
        mul_le_mul_of_nonneg_right (hwcol j hj i hi) (sq_nonneg _)
      _ = (p i)*(∑ j ∈ s, (v j i)^2) := (Finset.mul_sum ..).symm
      _ ≤ p i*(K*q i) := mul_le_mul_of_nonneg_left (hv i hi) (hp i hi)
      _ = _ := by ring
  calc
    _ ≤ ∑ j ∈ s, ∑ i ∈ s, (2*(w j i*(u j i)^2)+2*(w j i*(v j i)^2)) := by
      apply Finset.sum_le_sum
      intro j hj
      apply Finset.sum_le_sum
      intro i hi
      have h := mul_le_mul_of_nonneg_left (twoSquares (u j i) (v j i)) (hw j hj i hi)
      linarith only [h]
    _ = 2*(∑ j ∈ s, ∑ i ∈ s, w j i*(u j i)^2) +
        2*(∑ j ∈ s, ∑ i ∈ s, w j i*(v j i)^2) := by
      simp only [Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ _ := by linarith only [row,col]

#print axioms compressionSplit
#print axioms twoSquares
#print axioms electricSandwich
#print axioms traceDeficit
#print axioms productDeficit
#print axioms normalizedDifference
#print axioms quarterWeights
#print axioms quarterThreshold
#print axioms magneticPartial
#print axioms magneticCasimir
#print axioms windowCompression
end D06Electric
