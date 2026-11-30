import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/- Finite scalar and coefficient reductions for the exact replica
permutation identity and actual finite-energy saturation. Full physical
conditional Haar law and partition-color counting are analytic inputs. -/
namespace ReplicaPermutationUnionObstruction
open scoped BigOperators

/-- A positive absolute min/max density comparison gives a lower
probability for a positive Haar set in the true conditional ratio. -/
theorem finite_energy_lower (b lo hi Z T K : ℝ) (hb : 0 ≤ b)
    (hlo : 0 < lo) (hZ : 0 < Z)
    (hT : b*lo ≤ T) (hZhi : Z ≤ hi) (hhi : hi ≤ Real.exp K*lo) :
    b*Real.exp (-K) ≤ T/Z := by
  apply (le_div_iff₀ hZ).2
  have hp := mul_nonneg hb (Real.exp_pos (-K)).le
  calc
    _ ≤ b*Real.exp (-K)*(Real.exp K*lo) :=
      mul_le_mul_of_nonneg_left (hZhi.trans hhi) hp
    _ = b*lo := by rw [Real.exp_neg]; field_simp [ne_of_gt (Real.exp_pos K)]
    _ ≤ T := hT

/-- Exact union of m iid replicas at one site. A uniform positive
single-copy exit lower bound yields geometric hole-probability upper. -/
theorem replica_union_lower (p δ : ℝ) (m : ℕ)
    (_hδ : 0 ≤ δ) (hpd : δ ≤ p) (hp : p ≤ 1) :
    1-(1-δ)^m ≤ 1-(1-p)^m := by
  have h := pow_le_pow_left₀ (sub_nonneg.mpr hp) (by linarith : 1-p ≤ 1-δ) m
  linarith

/-- All k specified sites in the union: use the union bound on holes,
not spatial independence. -/
theorem all_sites_lower {ι : Type*} (S : Finset ι) (hole : ι → ℝ)
    (δ : ℝ) (m : ℕ) (P : ℝ)
    (hh : ∀ i ∈ S, hole i ≤ (1-δ)^m)
    (hP : 1-(∑ i ∈ S, hole i) ≤ P) :
    1-(S.card:ℝ)*(1-δ)^m ≤ P := by
  have hsum : (∑ i ∈ S, hole i) ≤ (S.card:ℝ)*(1-δ)^m := by
    calc
      _ ≤ ∑ _i ∈ S, (1-δ)^m := Finset.sum_le_sum hh
      _ = _ := by simp [nsmul_eq_mul]
  linarith

/-- Positive δ makes the union bound tend to full occupancy as m grows. -/
theorem hole_probability_tends_zero (δ : ℝ) (hδ : 0 < δ) (h1 : δ ≤ 1) :
    Filter.Tendsto (fun m : ℕ => (1-δ)^m) Filter.atTop (nhds 0) := by
  have h : |1-δ| < 1 := by rw [abs_of_nonneg (sub_nonneg.mpr h1)]; linarith
  exact tendsto_pow_atTop_nhds_zero_of_abs_lt_one h

open Polynomial

/-- Coefficient N of a falling factorial N(N-1)...(N-k) is
(-1)^k k!. This encodes the partition Möbius factor. -/
theorem falling_linear_coeff (k : ℕ) :
    ((X : Polynomial ℚ) * ∏ i ∈ Finset.range k, (X-C ((i+1:ℕ):ℚ))).coeff 1 =
      (-1:ℚ)^k * (k.factorial:ℚ) := by
  rw [coeff_X_mul,coeff_zero_prod]
  simp only [coeff_sub,coeff_X_zero,coeff_C_zero,zero_sub]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ,ih,pow_succ,Nat.factorial_succ,Nat.cast_mul]
    push_cast
    ring

/-- A product of two or more zero-constant falling factors has no
linear coefficient. State abstract polynomial equality after the actual
integer color-counting argument. -/
theorem restriction_cancellation {ι : Type*} (S : Finset ι)
    (f : ι → Polynomial ℚ) (P : Polynomial ℚ)
    (h : ∑ i ∈ S, f i = X*(X*P)) :
    ∑ i ∈ S, (f i).coeff 1 = 0 := by
  have hsum : (∑ i ∈ S, f i).coeff 1 = ∑ i ∈ S, (f i).coeff 1 := by
    classical
    induction S using Finset.induction_on with
    | empty => simp
    | @insert i S hi ih => simp [hi]
  rw [← hsum,h,coeff_X_mul,coeff_X_mul_zero]

/-- If a cumulant polynomial has a nonzero mth coefficient, no
r<m-degree law-independent replica kernel polynomial can equal it. -/
theorem fewer_replicas_degree (P Q : Polynomial ℚ) (r m : ℕ)
    (hP : P.natDegree ≤ r) (hr : r < m) (hQ : Q.coeff m ≠ 0) : P ≠ Q := by
  intro he
  apply hQ
  rw [← he]
  exact coeff_eq_zero_of_natDegree_lt (hP.trans_lt hr)

#print axioms finite_energy_lower
#print axioms replica_union_lower
#print axioms all_sites_lower
#print axioms hole_probability_tends_zero
#print axioms falling_linear_coeff
#print axioms restriction_cancellation
#print axioms fewer_replicas_degree
end ReplicaPermutationUnionObstruction
