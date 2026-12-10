import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace D06R128SoftScore

-- Bayes sign decision: the observation-wise squared error pays the smaller
-- of the two source-square masses on either side of zero.
theorem sign_risk {a b x y g t : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hx : x ≤ 0) (hy : 0 ≤ y)
    (h : t = a * (x-g)^2 + b * (y-g)^2) :
    min (a*x^2) (b*y^2) ≤ t := by
  rcases le_total 0 g with hg | hg
  · apply le_trans (min_le_left _ _)
    have hs : x^2 ≤ (x-g)^2 := by nlinarith [mul_nonpos_of_nonpos_of_nonneg hx hg, sq_nonneg g]
    nlinarith [mul_le_mul_of_nonneg_left hs ha, mul_nonneg hb (sq_nonneg (y-g))]
  · apply le_trans (min_le_right _ _)
    have hs : y^2 ≤ (y-g)^2 := by nlinarith [mul_nonpos_of_nonneg_of_nonpos hy hg, sq_nonneg g]
    nlinarith [mul_le_mul_of_nonneg_left hs hb, mul_nonneg ha (sq_nonneg (x-g))]

-- Unit input and decoder ray; c is their directional cosine, x the ratio
-- of moduli. A decoder on the wrong half-plane costs at least one.
theorem ray_risk (c x : ℝ) (hx : 0 ≤ x) :
    (1-c^2 ≤ 1-2*x*c+x^2) ∧
    (c ≤ 0 → 1 ≤ 1-2*x*c+x^2) := by
  constructor
  · nlinarith [sq_nonneg (x-c)]
  · intro hc; nlinarith [mul_nonpos_of_nonneg_of_nonpos hx hc, sq_nonneg x]

-- Cauchy collision bound for the *union* of lists, not a claimed
-- multiplicative chain rule for conditional chi-square information.
theorem list_collision {ι : Type*} [DecidableEq ι] (S : Finset ι) (p : ι → ℝ) :
    (∑ j ∈ S, p j)^2 ≤ S.card * ∑ j ∈ S, (p j)^2 := by
  simpa using (Finset.sum_mul_sq_le_sq_mul_sq S (fun _ => (1 : ℝ)) p)

-- Full finite output-average collision bound for a genuinely different list
-- at every observation. The unknown side label enters via the size of each
-- union list; no assumptions of independence of labels or outputs.
theorem weighted_decoder_lists {ι κ : Type*} [DecidableEq κ]
    (O : Finset ι) (J : Finset κ) (L : ι → Finset κ)
    (w : ι → ℝ) (p : ι → κ → ℝ) (K : ℝ)
    (hw : ∀ i, 0 ≤ w i) (hn : ∑ i ∈ O, w i = 1)
    (hsub : ∀ i, L i ⊆ J) (hc : ∀ i, ((L i).card : ℝ) ≤ K) :
    (∑ i ∈ O, w i * ∑ j ∈ L i, p i j)^2 ≤
       K * ∑ i ∈ O, w i * ∑ j ∈ J, (p i j)^2 := by
  let z (i : ι) := ∑ j ∈ L i, p i j
  have hrow (i : ι) : (z i)^2 ≤ K * ∑ j ∈ J, (p i j)^2 := by
    have hsum : (∑ j ∈ L i, (p i j)^2) ≤ ∑ j ∈ J, (p i j)^2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (hsub i) (fun j _ _ => sq_nonneg _)
    apply le_trans (list_collision (L i) (p i))
    exact mul_le_mul (hc i) hsum (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
      (le_trans (Nat.cast_nonneg _) (hc i))
  have h1 : (∑ i ∈ O, Real.sqrt (w i) * (Real.sqrt (w i) * z i)) =
      ∑ i ∈ O, w i * z i := by
    apply Finset.sum_congr rfl
    intro i _
    rw [← mul_assoc, ← sq, Real.sq_sqrt (hw i)]
  have h2 : (∑ i ∈ O, Real.sqrt (w i)^2) = 1 := by
    simpa only [Real.sq_sqrt (hw _)] using hn
  have h3 : (∑ i ∈ O, (Real.sqrt (w i) * z i)^2) =
      ∑ i ∈ O, w i * (z i)^2 := by
    apply Finset.sum_congr rfl
    intro i _
    rw [mul_pow, Real.sq_sqrt (hw i)]
  have hcauchy := Finset.sum_mul_sq_le_sq_mul_sq O
    (fun i => Real.sqrt (w i)) (fun i => Real.sqrt (w i) * z i)
  rw [h1,h2,h3,one_mul] at hcauchy
  apply le_trans hcauchy
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  simpa only [mul_left_comm K] using mul_le_mul_of_nonneg_left (hrow i) (hw i)

theorem list_to_loss {d a s m t : ℝ} 
    (h1 : 16 * (s/m)^2 * (1-a) ≤ d)
    (h2 : a ≤ Real.sqrt t) :
    16 * (s/m)^2 * (1-Real.sqrt t) ≤ d := by
  have h : 0 ≤ 16*(s/m)^2 := by positivity
  nlinarith [mul_le_mul_of_nonneg_left h2 h]

-- Elementary circular entropy bound: after comparing the integer-valued
-- lifted error to a two-sided geometric code, the remaining steps are real algebra.
theorem information_price (I C m d : ℝ) (hC : 0 < C) (hm : 0 < m)
    (h : m^2 ≤ Real.exp (2*I) * (C*(1+m^2*d))) :
    1 / (C * Real.exp (2*I)) ≤ m⁻¹^2 + d := by
  apply (div_le_iff₀ (mul_pos hC (Real.exp_pos _))).2
  have h1 : m^2 ≤ (1 + m^2*d) * (C * Real.exp (2*I)) := by linarith [show Real.exp (2*I) * (C*(1+m^2*d)) = (1+m^2*d)*(C*Real.exp (2*I)) by ring]
  rw [inv_pow, ← one_div]
  field_simp [ne_of_gt hm]
  nlinarith

#print axioms sign_risk
#print axioms ray_risk
#print axioms list_collision
#print axioms weighted_decoder_lists
#print axioms list_to_loss
#print axioms information_price
end D06R128SoftScore
