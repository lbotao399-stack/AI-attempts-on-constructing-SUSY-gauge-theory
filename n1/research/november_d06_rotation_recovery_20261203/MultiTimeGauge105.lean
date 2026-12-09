import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
open scoped BigOperators
namespace MultiTimeGauge105

/-- The two gap inequalities even for a growing slab. -/
theorem twoGaps (N L g : ℕ) (h : 2*L+2*g≤N) :
    L+g-L=g ∧ N-(L+g)-L≥g ∧ L+g≤N := by omega

/-- Squared spectral clock factor with only natural powers; no operator inversion. -/
theorem paddedClock (x y : ℝ) (N t L : ℕ) (ht : L≤t) (hN : t+L≤N) :
    (x^L*y^L)*(x^(N-t-L)*y^(t-L))=x^(N-t)*y^t := by
  have hi : L+(N-t-L)=N-t := by omega
  have hj : L+(t-L)=t := by omega
  calc
    (x^L*y^L)*(x^(N-t-L)*y^(t-L)) =
         (x^L*x^(N-t-L))*(y^L*y^(t-L)) := by ring
    _ = x^(L+(N-t-L))*y^(L+(t-L)) := by rw [pow_add,pow_add]
    _ = _ := by rw [hi,hj]

/-- A finite nonnegative spectral mask may be extracted using its minimum damping. -/
theorem maskedClock {I : Type*} (s : Finset I) (w d : I → ℝ) (δ c : ℝ)
    (hc : 0<c) (hw : ∀ i∈s, 0≤w i)
    (hd : ∀ i∈s, c≤d i) (hR : ∑ i∈s, d i*w i≤δ) :
    ∑ i∈s, w i ≤ δ/c := by
  apply (le_div_iff₀ hc).2
  rw [mul_comm,Finset.mul_sum]
  exact le_trans (Finset.sum_le_sum (fun i hi => mul_le_mul_of_nonneg_right (hd i hi) (hw i hi))) hR

/-- Matching a block with odd cardinality cannot be purely internal. -/
theorem oddBlockCrossing (n k crossings : ℕ) (h : 2*n+1=2*k+crossings) :
    crossings ≥ 1 ∧ ∃ j : ℕ, crossings=2*j+1 := by
  exact ⟨by omega, ⟨n-k, by omega⟩⟩

/-- Two separated odd blocks have no internally complete matchings. -/
theorem oddBlocksImpossible (n k : ℕ) : ¬ (2*n+1=2*k) := by omega

/-- Midpoint scalar AM-GM on nonnegative amplitudes (the weighted norm
uses p_i=x², p_j=y²). -/
theorem midpointAMGM (x y : ℝ) :
    x*y ≤ (x^2+y^2)/2 := by nlinarith [sq_nonneg (x-y)]

/-- A finite arithmetic probability-weight bound on an arbitrary matrix
spectator reducing to its rows and columns. -/
theorem midpointMatrix {I : Type*} [Fintype I] (x : I → ℝ)
    (B : I → I → ℝ) (c : ℝ) (hp : ∑ i, x i ^ 2 = 1)
    (hrow : ∀ i, (∑ j, B i j^2) ≤ c)
    (hcol : ∀ j, (∑ i, B i j^2) ≤ c) :
    (∑ i, ∑ j, x i*x j*B i j^2) ≤ c := by
  calc
    ∑ i, ∑ j, x i*x j*B i j^2
      ≤ ∑ i, ∑ j, ((x i^2+x j^2)/2)*B i j^2 := by
        apply Finset.sum_le_sum
        intro i _
        apply Finset.sum_le_sum
        intro j _
        exact mul_le_mul_of_nonneg_right (midpointAMGM (x i) (x j)) (sq_nonneg _)
    _ = (∑ i, ∑ j, (x i^2/2)*B i j^2) +
        (∑ i, ∑ j, (x j^2/2)*B i j^2) := by
      simp only [add_div,add_mul,Finset.sum_add_distrib]
    _ ≤ (∑ i, (x i^2/2)*c) + (∑ j, (x j^2/2)*c) := by
      apply add_le_add
      · apply Finset.sum_le_sum
        intro i _
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (hrow i) (div_nonneg (sq_nonneg _) (by norm_num))
      · rw [Finset.sum_comm]
        apply Finset.sum_le_sum
        intro j _
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (hcol j) (div_nonneg (sq_nonneg _) (by norm_num))
    _ = c := by
      rw [← Finset.sum_mul]
      simp_rw [div_eq_mul_inv]
      rw [← Finset.sum_mul, hp]
      ring

#print axioms midpointAMGM
#print axioms midpointMatrix
#print axioms twoGaps
#print axioms paddedClock
#print axioms maskedClock
#print axioms oddBlockCrossing
#print axioms oddBlocksImpossible
end MultiTimeGauge105
