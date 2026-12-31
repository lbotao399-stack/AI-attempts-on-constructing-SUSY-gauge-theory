import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/- Finite word-price algebra and exact geometric sums for a conditional
effective covariance admission. Actual entry words, connected physical
supports, Majorana structure and common-germ receipts remain analytic. -/
namespace EffectiveWordAdmission
open scoped BigOperators

/-- Nonnegative square-root entry price controls the row sum of
absolute entry words, without needing an operator-to-entry converse. -/
theorem square_root_row {ι : Type*} (S : Finset ι) (a p : ι → ℝ)
    (hp : ∀ i ∈ S, 0 ≤ p i) (ha : ∀ i ∈ S, a i ≤ p i^2) :
    (∑ i ∈ S, a i) ≤ (∑ i ∈ S, p i)^2 := by
  exact (Finset.sum_le_sum ha).trans (Finset.sum_sq_le_sq_sum_of_nonneg hp)

section ProductWords
variable {ι κ μ : Type*} [DecidableEq κ]

/-- Concatenation of entry words and one fixed starting row; the
intermediate index is matched rather than summed unrestrictedly. -/
theorem concat_endpoint (X : Finset ι) (Y : Finset μ)
    (src : ι → κ) (mid : ι → κ) (inY : μ → κ)
    (p : ι → ℝ) (q : μ → ℝ) (HA HB : ℝ) (i : κ)
    (hp : ∀ a ∈ X, 0 ≤ p a) (hHB : 0 ≤ HB)
    (hrowA : ∑ a ∈ X.filter (fun a => src a=i), p a ≤ HA)
    (hrowB : ∀ j, ∑ b ∈ Y.filter (fun b => inY b=j), q b ≤ HB) :
    (∑ a ∈ X.filter (fun a => src a=i), p a *
      ∑ b ∈ Y.filter (fun b => inY b=mid a), q b) ≤ HA*HB := by
  calc
    _ ≤ ∑ a ∈ X.filter (fun a => src a=i), p a*HB := by
      apply Finset.sum_le_sum
      intro a ha
      exact mul_le_mul_of_nonneg_left (hrowB (mid a)) (hp a (Finset.mem_filter.mp ha).1)
    _ = (∑ a ∈ X.filter (fun a => src a=i), p a)*HB := by rw [Finset.sum_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right hrowA hHB

/-- A spatial hit on the union lies on A or on B.  Anchor that
occurrence and use the other word's appropriate row/column sum. -/
theorem concat_hit (X : Finset ι) (Y : Finset μ)
    (mid : ι → κ) (inY : μ → κ) (p : ι → ℝ) (q : μ → ℝ)
    (HA HB BA BB : ℝ)
    (hitA : ι → Prop) [DecidablePred hitA]
    (hitB : μ → Prop) [DecidablePred hitB]
    (hp : ∀ a ∈ X, 0 ≤ p a) (hq : ∀ b ∈ Y, 0 ≤ q b)
    (hHA : 0 ≤ HA) (hHB : 0 ≤ HB)
    (hrowB : ∀ j, ∑ b ∈ Y.filter (fun b => inY b=j), q b ≤ HB)
    (hcolA : ∀ j, ∑ a ∈ X.filter (fun a => mid a=j), p a ≤ HA)
    (hBA : ∑ a ∈ X.filter hitA, p a ≤ BA)
    (hBB : ∑ b ∈ Y.filter hitB, q b ≤ BB) :
    (∑ a ∈ X, ∑ b ∈ Y,
      if mid a=inY b ∧ (hitA a ∨ hitB b) then p a*q b else 0) ≤ BA*HB+HA*BB := by
  classical
  have hsplit :
      (∑ a ∈ X, ∑ b ∈ Y,
        if mid a=inY b ∧ (hitA a ∨ hitB b) then p a*q b else 0) ≤
      (∑ a ∈ X, ∑ b ∈ Y, if mid a=inY b ∧ hitA a then p a*q b else 0) +
      (∑ a ∈ X, ∑ b ∈ Y, if mid a=inY b ∧ hitB b then p a*q b else 0) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro a ha
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro b hb
    have hn := mul_nonneg (hp a ha) (hq b hb)
    by_cases he : mid a=inY b <;> by_cases hA : hitA a <;>
      by_cases hB : hitB b <;> simp [he,hA,hB,hn]
  have hAeq :
      (∑ a ∈ X, ∑ b ∈ Y, if mid a=inY b ∧ hitA a then p a*q b else 0) =
        ∑ a ∈ X.filter hitA, p a*∑ b ∈ Y.filter (fun b => inY b=mid a), q b := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro a _
    by_cases h : hitA a
    · simp only [h, and_true, ite_true]
      rw [Finset.sum_filter, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro b _
      by_cases hb : mid a=inY b
      · simp [hb]
      · simp [hb, Ne.symm hb]
    · simp [h]
  have hBeq :
      (∑ a ∈ X, ∑ b ∈ Y, if mid a=inY b ∧ hitB b then p a*q b else 0) =
        ∑ b ∈ Y.filter hitB, (∑ a ∈ X.filter (fun a => mid a=inY b), p a)*q b := by
    rw [Finset.sum_comm, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro b _
    by_cases h : hitB b
    · simp only [h, and_true, ite_true]
      rw [Finset.sum_filter, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro a _
      split <;> simp_all
    · simp [h]
  have hAb : (∑ a ∈ X.filter hitA, p a*∑ b ∈ Y.filter (fun b => inY b=mid a), q b) ≤ BA*HB := by
    calc
      _ ≤ ∑ a ∈ X.filter hitA, p a*HB := by
        apply Finset.sum_le_sum
        intro a ha
        exact mul_le_mul_of_nonneg_left (hrowB _) (hp a (Finset.mem_filter.mp ha).1)
      _ = (∑ a ∈ X.filter hitA, p a)*HB := by rw [Finset.sum_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right hBA hHB
  have hBb : (∑ b ∈ Y.filter hitB, (∑ a ∈ X.filter (fun a => mid a=inY b), p a)*q b) ≤ HA*BB := by
    calc
      _ ≤ ∑ b ∈ Y.filter hitB, HA*q b := by
        apply Finset.sum_le_sum
        intro b hb
        exact mul_le_mul_of_nonneg_right (hcolA _) (hq b (Finset.mem_filter.mp hb).1)
      _ = HA*∑ b ∈ Y.filter hitB, q b := by rw [Finset.mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left hBB hHA
  rw [hAeq,hBeq] at hsplit
  exact hsplit.trans (add_le_add hAb hBb)
end ProductWords

/-- A alternating word (AΔ)^n A has n+1 A factors and n Δ factors. -/
theorem alternating_endpoint_cost (HA HD : ℝ) (n : ℕ) :
    HA^(n+1)*HD^n = HA*(HA*HD)^n := by rw [pow_succ, mul_pow]; ring

/-- The first placement of a root in AΔ followed by a shorter
alternating word obeys the stated closed recurrence.  This formula
is written with n=0 handled separately and contains no q^-1. -/
theorem alternating_hit_step (HA HD BA BD : ℝ) (n : ℕ) :
    let q := HA*HD
    (BA*HD+HA*BD)*HA*q^(n+1) +
      q*((n+2:ℕ):ℝ)*BA*q^(n+1) +
      q*((n+1:ℕ):ℝ)*BD*HA^2*q^n =
      ((n+3:ℕ):ℝ)*BA*q^(n+2) +
      ((n+2:ℕ):ℝ)*BD*HA^2*q^(n+1) := by
  dsimp
  simp only [Nat.cast_add, Nat.cast_ofNat, pow_succ]
  ring

/-- Summed endpoint price, with q≥0 and q<1. -/
theorem inverse_endpoint_sum (HA q : ℝ) (hq0 : 0 ≤ q) (hq1 : q < 1) :
    (∑' n : ℕ, HA*q^n) = HA/(1-q) := by
  rw [tsum_mul_left, tsum_geometric_of_lt_one hq0 hq1, div_eq_mul_inv]

/-- Summed hit price, reindexing Δ-root words from n≥1 to n−1≥0.
No division by q is used, so this also covers Δ=0. -/
theorem inverse_hit_sum (HA BA BD q : ℝ) (hq0 : 0 ≤ q) (hq1 : q < 1) :
    (∑' n : ℕ, (((n+1:ℕ):ℝ)*BA*q^n +
      ((n+1:ℕ):ℝ)*BD*HA^2*q^n)) =
        (BA+BD*HA^2)/(1-q)^2 := by
  have hnorm : ‖q‖ < 1 := by rwa [Real.norm_eq_abs, abs_of_nonneg hq0]
  have hg := tsum_choose_mul_geometric_of_norm_lt_one 1 hnorm
  simp only [Nat.choose_one_right] at hg
  calc
    _ = ∑' n : ℕ, (BA+BD*HA^2)*(((n+1:ℕ):ℝ)*q^n) := by
      apply tsum_congr
      intro n
      ring
    _ = _ := by rw [tsum_mul_left,hg]; ring

/-- Cyclic rooted coefficient: n roots of one type cancel the 1/n,
leaving 1/2.  Positivity of n is essential. -/
theorem cyclic_root_cancellation (n : ℕ) (hn : 0 < n) (p : ℝ) :
    ((n:ℝ)*p)/(2*(n:ℝ)) = p/2 := by
  have h : (n:ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
  field_simp

/-- The log-Pf rooted series, reindexed n≥1 to n−1≥0. This
geometric identity is separate from actual Pfaffian orientation. -/
theorem pf_hit_sum (HA HD BA BD : ℝ)
    (hq0 : 0 ≤ HA*HD) (hq1 : HA*HD < 1) :
    (∑' n : ℕ,
      (BA^2*HA^(2*n)*HD^(2*n+2) +
        BD^2*HA^(2*n+2)*HD^(2*n))/2) =
      (BA^2*HD^2+BD^2*HA^2)/(2*(1-(HA*HD)^2)) := by
  have hq0' : 0 ≤ (HA*HD)^2 := sq_nonneg _
  have hq1' : (HA*HD)^2 < 1 := by
    simpa using (sq_lt_sq₀ hq0 (by norm_num : 0 ≤ (1:ℝ))).2 hq1
  calc
    _ = ∑' n : ℕ, ((BA^2*HD^2+BD^2*HA^2)/2)*((HA*HD)^2)^n := by
      apply tsum_congr
      intro n
      simp only [pow_add, pow_mul, mul_pow]
      ring
    _ = _ := by
      rw [tsum_mul_left, tsum_geometric_of_lt_one hq0' hq1']
      have hne : 1-(HA*HD)^2 ≠ 0 := by linarith
      field_simp [hne]

/-- Exact finite remainder for the noncommutative Dyson equation;
no analytic series convergence needed for this identity. -/
theorem dyson_remainder {R : Type*} [Ring R] (T A S : R)
    (h : S=A+T*S) (n : ℕ) :
    S = (∑ k ∈ Finset.range n, T^k*A)+T^n*S := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc
      S = (∑ k ∈ Finset.range n, T^k*A)+T^n*S := ih
      _ = (∑ k ∈ Finset.range n, T^k*A)+T^n*(A+T*S) :=
        congrArg (fun X => (∑ k ∈ Finset.range n, T^k*A)+T^n*X) h
      _ = _ := by rw [Finset.sum_range_succ,pow_succ]; noncomm_ring

/-- Physical M=M0+Δ, A inverse of M0, S inverse of M. The finite
Dyson residual is exactly (−AΔ)^n S. -/
theorem dyson_pin_remainder {R : Type*} [Ring R] (M0 Δ A S : R)
    (hA : A*M0=1) (hS : (M0+Δ)*S=1) (n : ℕ) :
    S = (∑ k ∈ Finset.range n, (-(A*Δ))^k*A)+(-(A*Δ))^n*S := by
  have hh : (1+A*Δ)*S=A := by
    calc
      _ = ((A*M0)+A*Δ)*S := by rw [hA]
      _ = A*((M0+Δ)*S) := by noncomm_ring
      _ = _ := by rw [hS,mul_one]
  apply dyson_remainder
  calc
    S = ((1+A*Δ)*S) + (-(A*Δ))*S := by noncomm_ring
    _ = _ := by rw [hh]

def endpointMajorant (HA HD : ℝ) (n : ℕ) : ℝ := HA*(HA*HD)^n

def hitMajorant (HA HD BA BD : ℝ) : ℕ → ℝ
  | 0 => BA
  | n+1 => ((n+2:ℕ):ℝ)*BA*(HA*HD)^(n+1) +
      ((n+1:ℕ):ℝ)*BD*HA^2*(HA*HD)^n

theorem endpoint_step (HA HD : ℝ) (n : ℕ) :
    endpointMajorant HA HD (n+1) = (HA*HD)*endpointMajorant HA HD n := by
  unfold endpointMajorant
  rw [pow_succ]
  ring

theorem hit_step (HA HD BA BD : ℝ) (n : ℕ) :
    hitMajorant HA HD BA BD (n+1) =
      (BA*HD+HA*BD)*endpointMajorant HA HD n +
        (HA*HD)*hitMajorant HA HD BA BD n := by
  cases n with
  | zero => simp [hitMajorant,endpointMajorant]; ring
  | succ n =>
    simp [hitMajorant,endpointMajorant,pow_succ,Nat.cast_succ]
    ring

/-- Any actual finite-word chain satisfying the endpoint/union-hit
concatenation receipts is bounded by the displayed closed majorants. -/
theorem alternating_price_induction (HA HD BA BD : ℝ)
    (hA : 0 ≤ HA) (hD : 0 ≤ HD) (hBA : 0 ≤ BA) (hBD : 0 ≤ BD)
    (H B : ℕ → ℝ) (hH0 : H 0 ≤ HA) (hB0 : B 0 ≤ BA)
    (hH : ∀ n, H (n+1) ≤ (HA*HD)*H n)
    (hB : ∀ n, B (n+1) ≤ (BA*HD+HA*BD)*H n+(HA*HD)*B n) :
    ∀ n, H n ≤ endpointMajorant HA HD n ∧ B n ≤ hitMajorant HA HD BA BD n := by
  intro n
  induction n with
  | zero => exact ⟨by simpa [endpointMajorant] using hH0,by simpa [hitMajorant] using hB0⟩
  | succ n ih =>
    rw [endpoint_step,hit_step]
    have hq : 0 ≤ HA*HD := mul_nonneg hA hD
    have hqB : 0 ≤ BA*HD+HA*BD :=
      add_nonneg (mul_nonneg hBA hD) (mul_nonneg hA hBD)
    exact ⟨(hH n).trans (mul_le_mul_of_nonneg_left ih.1 hq),
      (hB n).trans (add_le_add (mul_le_mul_of_nonneg_left ih.1 hqB)
        (mul_le_mul_of_nonneg_left ih.2 hq))⟩

#print axioms endpoint_step
#print axioms hit_step
#print axioms alternating_price_induction

#print axioms square_root_row
#print axioms concat_endpoint
#print axioms concat_hit
#print axioms alternating_endpoint_cost
#print axioms alternating_hit_step
#print axioms inverse_endpoint_sum
#print axioms inverse_hit_sum
#print axioms cyclic_root_cancellation
#print axioms pf_hit_sum
#print axioms dyson_remainder
#print axioms dyson_pin_remainder
end EffectiveWordAdmission
