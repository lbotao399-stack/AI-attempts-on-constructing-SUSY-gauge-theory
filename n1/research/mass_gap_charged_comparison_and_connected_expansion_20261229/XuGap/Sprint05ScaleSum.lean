import XuGap.Sprint05ScalePairs
import Mathlib.Data.Real.Sqrt

/-! Finite placement sum with one independent dyadic shell per child.
The count inputs are an absolute bound per placement and a summed bound.
They scale differently and neither one alone gives the conclusion. -/
open Finset

namespace XuGap.Sprint05

noncomputable def profile (h j : ℕ) : ℝ :=
  min (2^j) (2^(2*h) * (1/2:ℝ)^j)

theorem shell_payoff (h j : ℕ) :
    (1/2:ℝ)^(3*j) * 2^(4*j) *
      ((1/2:ℝ)^(3*j) * min (2^(4*j)) (2^(4*h))) ≤ (profile h j)^2 := by
  unfold profile
  have he : (1/2:ℝ)^(3*j) * 2^(4*j) = (2:ℝ)^j := by
    rw [pow_mul, pow_mul, ← mul_pow]
    norm_num
  rw [he]
  rcases min_choice ((2:ℝ)^j) (2^(2*h) * (1/2:ℝ)^j) with hl | hr
  · rw [hl, sq]
    exact mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)).trans_eq he)
      (by positivity)
  · rw [hr]
    refine (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity))
      (by positivity : (0:ℝ) ≤ 2^j)).trans_eq ?_
    rw [← mul_assoc, pow_mul (1/2:ℝ) 3 j, ← mul_pow,
      mul_pow ((2:ℝ)^(2*h)) ((1/2:ℝ)^j) 2, ← pow_mul,
      ← pow_mul, mul_comm j 2, show 2*h*2 = 4*h by omega, mul_comm]
    rw [pow_mul (1/2:ℝ) 2 j]
    norm_num

theorem placement_shell_sum {X : Type} [Fintype X] (n h M : ℕ)
    (N : (Fin n → ℕ) → X → ℝ) (w : X → ℝ) (P Q : ℝ)
    (hw : ∀ x, 0 ≤ w x) (hP : 0 ≤ P) (hQ : 0 ≤ Q)
    (hN : ∀ s x, 0 ≤ N s x)
    (hpoint : ∀ s x, N s x ≤ P * ∏ i, min (2^(4*s i)) (2^(4*h)))
    (hmass : ∀ s, (∑ x, w x * N s x) ≤ Q * ∏ i, 2^(4*s i)) :
    (∑ x, w x * (∑ s ∈ Fintype.piFinset (fun _ : Fin n => range M),
      (∏ i, (1/2:ℝ)^(3*s i)) * N s x)^2) ≤
      (Q*P) * ((3:ℝ) * 2^h)^(2*n) := by
  let S := Fintype.piFinset (fun _ : Fin n => range M)
  let a := fun s : Fin n → ℕ => ∏ i, (1/2:ℝ)^(3*s i)
  let b := fun s : Fin n → ℕ => Real.sqrt (Q*P) * ∏ i, profile h (s i)
  have ha (s) : 0 ≤ a s := prod_nonneg fun _ _ => by positivity
  have hb (s) : 0 ≤ b s :=
    mul_nonneg (Real.sqrt_nonneg _) (prod_nonneg fun _ _ => by unfold profile; positivity)
  have hs (s : Fin n → ℕ) : (∑ x, w x * (a s * N s x)^2) ≤ b s ^ 2 := by
    let q := P * ∏ i, min ((2:ℝ)^(4*s i)) (2^(4*h))
    let r := Q * ∏ i, (2:ℝ)^(4*s i)
    refine count_square_bound w _ _ (a s * q) (a s * r) hw
      (fun x => mul_nonneg (ha s) (hN s x))
      (fun x => mul_le_mul_of_nonneg_left (hpoint s x) (ha s)) ?_ ?_ ?_
    · exact mul_nonneg (ha _) (mul_nonneg hP (prod_nonneg fun _ _ => by positivity))
    · simp_rw [mul_left_comm (w _) (a s), ← mul_sum]
      exact mul_le_mul_of_nonneg_left (hmass s) (ha s)
    · unfold b q r a
      rw [mul_pow, Real.sq_sqrt (mul_nonneg hQ hP), ← prod_pow]
      rw [mul_left_comm _ Q, mul_left_comm _ P, mul_mul_mul_comm Q _ P,
        ← prod_mul_distrib, ← prod_mul_distrib, ← prod_mul_distrib]
      exact mul_le_mul_of_nonneg_left (prod_le_prod (fun i _ => by positivity)
        (fun i _ => shell_payoff h (s i))) (mul_nonneg hQ hP)
  refine (scale_pair_bound S w (fun s x => a s * N s x) b hw (fun s _ => hb s)
    (fun s _ => hs s)).trans ?_
  unfold b S
  rw [← mul_sum, ← Finset.sum_pow', mul_pow, Real.sq_sqrt (mul_nonneg hQ hP),
    ← pow_mul, mul_comm n 2]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (sum_nonneg fun i _ => by positivity) (dyadic_capacity h M) _)
    (mul_nonneg hQ hP)

end XuGap.Sprint05

#print axioms XuGap.Sprint05.shell_payoff
#print axioms XuGap.Sprint05.placement_shell_sum
