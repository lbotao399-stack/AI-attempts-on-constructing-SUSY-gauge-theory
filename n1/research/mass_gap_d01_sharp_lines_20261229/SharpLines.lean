import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Finite estimates in sharp_lines.md §§3–5, mixed_rows.md §6 and interpolation.md §3. All norm and angle estimates
are over the actual complex row space. The singular block bounds and
the original integrated source estimates are separate inputs.
-/

open scoped BigOperators InnerProductSpace
open Finset

namespace SharpLines

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {ι κ : Type*}

/-- The quaternion relation forces a vector and its partner to be orthogonal. -/
theorem partner_orthogonal (J : E → E)
    (hJ : ∀ u v, ⟪J u, J v⟫_ℂ = ⟪v, u⟫_ℂ)
    (hJJ : ∀ u, J (J u) = -u) (u : E) : ⟪u, J u⟫_ℂ = 0 := by
  have h := hJ (J u) u
  rw [hJJ, inner_neg_left] at h
  exact CharZero.neg_eq_self_iff.mp h

theorem pair_norm (J : E → E)
    (hJ : ∀ u v, ⟪J u, J v⟫_ℂ = ⟪v, u⟫_ℂ)
    (hJJ : ∀ u, J (J u) = -u) (hN : ∀ u, ‖J u‖ = ‖u‖)
    (u : E) (a b : ℂ) :
    ‖a • u + b • J u‖ ^ 2 = (‖a‖ ^ 2 + ‖b‖ ^ 2) * ‖u‖ ^ 2 := by
  have h : ⟪a • u, b • J u⟫_ℂ = 0 := by
    rw [inner_smul_left, inner_smul_right, partner_orthogonal J hJ hJJ, mul_zero, mul_zero]
  rw [sq _, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ h,
      norm_smul, norm_smul, hN]
  ring

/-- Every direction in the projected quaternion line sees the same angle.
There is no commutation premise between Q and S. -/
theorem pair_scale (J : E → E)
    (hJ : ∀ u v, ⟪J u, J v⟫_ℂ = ⟪v, u⟫_ℂ)
    (hJJ : ∀ u, J (J u) = -u) (hN : ∀ u, ‖J u‖ = ‖u‖)
    (e : E) (he : ‖e‖ = 1) (Q S : E →ₗ[ℂ] E)
    (hQ : ∀ y, ∃ a b : ℂ, Q y = a • e + b • J e)
    (hS : S (J e) = J (S e)) (y : E) :
    ‖S (Q y)‖ = ‖S e‖ * ‖Q y‖ := by
  obtain ⟨a, b, hy⟩ := hQ y
  apply (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp
  rw [hy, map_add, map_smul, map_smul, hS, pair_norm J hJ hJJ hN, mul_pow,
      pair_norm J hJ hJJ hN, he]
  ring

/-- Orthogonal height pieces can be summed before losing either square budget. -/
theorem sum_products (s : Finset ι) (a b : ι → ℝ) (A B : ℝ)
    (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hA : ∑ i ∈ s, a i ^ 2 ≤ A ^ 2) (hB : ∑ i ∈ s, b i ^ 2 ≤ B ^ 2) :
    ∑ i ∈ s, a i * b i ≤ A * B := by
  exact (Real.sum_mul_le_sqrt_mul_sqrt s a b).trans
    (mul_le_mul (Real.sqrt_le_iff.mpr ⟨ha, hA⟩)
      (Real.sqrt_le_iff.mpr ⟨hb, hB⟩) (Real.sqrt_nonneg _) ha)

/-- Cancel the matching angle after projecting the error on the same
singular space. The zero angle is handled by the vanishing input block. -/
theorem one_block (s : Finset κ) (y : κ → E) (Q S : E →ₗ[ℂ] E)
    (t n a b : ℝ) (ht : 0 ≤ t) (hn : 0 ≤ n) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hz : t = 0 → ∀ c ∈ s, y c = 0)
    (hscale : ∀ u, ‖S (Q u)‖ = t * ‖Q u‖)
    (hd : ∑ c ∈ s, ‖S (y c)‖ ≤ n * t * a)
    (ho : ∑ c ∈ s, ‖S (y c - Q (y c))‖ ≤ n * t * b) :
    ∑ c ∈ s, ‖Q (y c)‖ ≤ n * (a + b) := by
  rcases ht.eq_or_lt with h | h
  · rw [sum_eq_zero (fun c hc => by rw [hz h.symm c hc, map_zero, norm_zero])]
    exact mul_nonneg hn (add_nonneg ha hb)
  apply le_of_mul_le_mul_left _ h
  calc
    t * ∑ c ∈ s, ‖Q (y c)‖ = ∑ c ∈ s, ‖S (Q (y c))‖ := by
      simp only [mul_sum, hscale]
    _ ≤ ∑ c ∈ s, (‖S (y c)‖ + ‖S (y c - Q (y c))‖) := by
      refine sum_le_sum (fun c _ => ?_)
      have hdiff : S (y c) - S (y c - Q (y c)) = S (Q (y c)) := by
        rw [map_sub, sub_sub_cancel]
      simpa only [hdiff] using norm_sub_le (S (y c)) (S (y c - Q (y c)))
    _ ≤ n * t * a + n * t * b := by rw [sum_add_distrib]; exact add_le_add hd ho
    _ = t * (n * (a + b)) := by ring

/-- Equation (4) for a unit input line. `n` is the norm of the original
input. The two per-block hypotheses are precisely (6), with the unnormalized
angle retained. The perpendicular estimate is used only after reassembly. -/
theorem matching_blocks (I : Finset ι) (s : Finset κ)
    (J : E → E) (hJ : ∀ u v, ⟪J u, J v⟫_ℂ = ⟪v, u⟫_ℂ)
    (hJJ : ∀ u, J (J u) = -u) (hN : ∀ u, ‖J u‖ = ‖u‖)
    (e : E) (he : ‖e‖ = 1) (Q : E →ₗ[ℂ] E) (S : ι → E →ₗ[ℂ] E)
    (hQ : ∀ y, ∃ a b : ℂ, Q y = a • e + b • J e)
    (hS : ∀ i ∈ I, S i (J e) = J (S i e))
    (y : ι → κ → E) (v m p u : ι → ℝ)
    (hv : ∀ i ∈ I, 0 ≤ v i) (hm : ∀ i ∈ I, 0 ≤ m i)
    (hp : ∀ i ∈ I, 0 ≤ p i) (hu : ∀ i ∈ I, 0 ≤ u i)
    (n V M P U : ℝ) (hn : 0 ≤ n) (hV : 0 ≤ V) (hM : 0 ≤ M) (hP : 0 ≤ P)
    (hU : 0 ≤ U)
    (sv : ∑ i ∈ I, v i ^ 2 ≤ V ^ 2) (sm : ∑ i ∈ I, m i ^ 2 ≤ M ^ 2)
    (sp : ∑ i ∈ I, p i ^ 2 ≤ P ^ 2) (su : ∑ i ∈ I, u i ^ 2 ≤ U ^ 2)
    (hz : ∀ i ∈ I, ‖S i e‖ = 0 → ∀ c ∈ s, y i c = 0)
    (hd : ∀ i ∈ I, ∑ c ∈ s, ‖S i (y i c)‖ ≤ n * ‖S i e‖ * (v i * m i))
    (ho : ∀ i ∈ I, ∑ c ∈ s, ‖S i (y i c - Q (y i c))‖ ≤ n * ‖S i e‖ * (p i * u i))
    (hr : ∑ c ∈ s, ‖(∑ i ∈ I, y i c) - Q (∑ i ∈ I, y i c)‖ ≤ n * P * U) :
    ∑ c ∈ s, ‖∑ i ∈ I, y i c‖ ≤ n * (V * M + 2 * P * U) := by
  have hpar : ∑ c ∈ s, ‖Q (∑ i ∈ I, y i c)‖ ≤ n * (V * M + P * U) := by
    calc
      _ ≤ ∑ c ∈ s, ∑ i ∈ I, ‖Q (y i c)‖ := by
        refine sum_le_sum (fun c _ => ?_)
        rw [map_sum]
        exact norm_sum_le _ _
      _ = ∑ i ∈ I, ∑ c ∈ s, ‖Q (y i c)‖ := sum_comm
      _ ≤ ∑ i ∈ I, n * (v i * m i + p i * u i) := by
        exact sum_le_sum (fun i hi =>
          one_block s (y i) Q (S i) _ _ _ _ (norm_nonneg _) hn
            (mul_nonneg (hv i hi) (hm i hi)) (mul_nonneg (hp i hi) (hu i hi)) (hz i hi)
            (pair_scale J hJ hJJ hN e he Q (S i) hQ (hS i hi)) (hd i hi) (ho i hi))
      _ ≤ n * (V * M + P * U) := by
        rw [← mul_sum, sum_add_distrib]
        exact mul_le_mul_of_nonneg_left
          (add_le_add (sum_products I v m V M hV hM sv sm)
            (sum_products I p u P U hP hU sp su)) hn
  calc
    _ ≤ ∑ c ∈ s, (‖Q (∑ i ∈ I, y i c)‖ +
          ‖(∑ i ∈ I, y i c) - Q (∑ i ∈ I, y i c)‖) := by
      refine sum_le_sum (fun c _ => ?_)
      have htri (x : E) : ‖x‖ ≤ ‖Q x‖ + ‖x - Q x‖ := by
        have h := norm_add_le (Q x) (x - Q x)
        rwa [add_comm (Q x), sub_add_cancel] at h
      exact htri _
    _ ≤ n * (V * M + P * U) + n * P * U := by
      rw [sum_add_distrib]
      exact add_le_add hpar hr
    _ = _ := by ring

/-- Recover a compulsory zero coefficient from all positive coefficients
and the unfiltered star. This uses the undivided exterior vector. -/
theorem zero_atom {F : Type*} [NormedAddCommGroup F]
    (s : Finset ι) (z : ι → F) (zero star : F)
    (h : star = zero + ∑ c ∈ s, z c) :
    ‖zero‖ + ∑ c ∈ s, ‖z c‖ ≤ ‖star‖ + 2 * ∑ c ∈ s, ‖z c‖ := by
  have h0 : zero = star - ∑ c ∈ s, z c := by rw [h, add_sub_cancel_right]
  have h1 : ‖zero‖ ≤ ‖star‖ + ∑ c ∈ s, ‖z c‖ := by
    rw [h0]
    exact (norm_sub_le _ _).trans (add_le_add le_rfl (norm_sum_le _ _))
  linarith

/-- Add both zero atoms, including a possible coefficient supported only
where both missing lines are supplied. -/
theorem both_zero_atoms {F : Type*} [NormedAddCommGroup F]
    (s : Finset ι) (d : Finset κ) (z : ι → κ → F)
    (zeroPos starPos : κ → F) (posZero posStar : ι → F) (zz sz : F)
    (h₁ : ∀ j ∈ d, starPos j = zeroPos j + ∑ i ∈ s, z i j)
    (h₂ : ∀ i ∈ s, posStar i = posZero i + ∑ j ∈ d, z i j)
    (h₃ : sz = zz + ∑ i ∈ s, posZero i) :
    ‖zz‖ + (∑ i ∈ s, ‖posZero i‖) + (∑ j ∈ d, ‖zeroPos j‖) +
      (∑ i ∈ s, ∑ j ∈ d, ‖z i j‖) ≤
    ‖sz‖ + (∑ j ∈ d, ‖starPos j‖) + 2 * (∑ i ∈ s, ‖posStar i‖) +
      4 * (∑ i ∈ s, ∑ j ∈ d, ‖z i j‖) := by
  have a := sum_le_sum (fun j hj =>
    zero_atom s (fun i => z i j) (zeroPos j) (starPos j) (h₁ j hj))
  have b := sum_le_sum (fun i hi => zero_atom d (z i) (posZero i) (posStar i) (h₂ i hi))
  simp only [sum_add_distrib, ← mul_sum] at a b
  rw [sum_comm (s := d) (t := s)] at a
  linarith only [a, b, zero_atom s posZero zz sz h₃]

/-- One entry is determined by an unfiltered star and all other entries. -/
theorem erase_sum {F : Type*} [NormedAddCommGroup F] [DecidableEq ι]
    (s : Finset ι) (z : ι → F) {i : ι} (hi : i ∈ s) :
    ∑ j ∈ s, ‖z j‖ ≤ ‖∑ j ∈ s, z j‖ + 2 * ∑ j ∈ s.erase i, ‖z j‖ := by
  have h := zero_atom (s.erase i) z (z i) (∑ j ∈ s, z j) (add_sum_erase _ _ hi).symm
  rw [add_sum_erase s (fun j => ‖z j‖) hi] at h
  exact h

/-- First omit the column called zero. In every other column remove the
diagonal using the opposite star. The estimate counts a tie only once. -/
theorem off_diagonal {F : Type*} [NormedAddCommGroup F] [DecidableEq ι]
    (s : Finset ι) (z : ι → ι → F) {o : ι} (ho : o ∈ s) :
    ∑ i ∈ s, ∑ j ∈ s, ‖z i j‖ ≤
    (∑ i ∈ s, ‖∑ j ∈ s, z i j‖) + 2 * (∑ j ∈ s.erase o, ‖∑ i ∈ s, z i j‖) +
      4 * (∑ j ∈ s.erase o, ∑ i ∈ s.erase j, ‖z i j‖) := by
  have a := sum_le_sum (s := s) (fun i _ => erase_sum s (z i) ho)
  have b := sum_le_sum (s := s.erase o)
    (fun j hj => erase_sum s (fun i => z i j) (mem_of_mem_erase hj))
  simp only [sum_add_distrib, ← mul_sum] at a b
  rw [sum_comm (s := s) (t := s.erase o)] at a
  linarith only [a, b]

/-- Count the choices of the partner of one labeled slot. -/
def matchCount : ℕ → ℕ
  | 0 => 1
  | 1 => 1
  | n + 2 => matchCount (n + 1) + (n + 1) * matchCount n

/-- Uniform comparison for a positive recurrence with a singleton cost
and a direct-pair cost, as in the majorant (4) of interpolation.md.
The bounds may use the largest cost across a whole finite roster. -/
theorem matching_majorant (v : ℕ → ℝ) (L : ℝ) (hL : 0 ≤ L)
    (h₀ : v 0 ≤ 1) (h₁ : v 1 ≤ L)
    (h : ∀ n : ℕ, v (n + 2) ≤ L * v (n + 1) + (n + 1 : ℝ) * L ^ 2 * v n) :
    ∀ n : ℕ, v n ≤ (matchCount n : ℝ) * L ^ n := by
  intro n
  induction n using Nat.twoStepInduction with
  | zero => simpa [matchCount] using h₀
  | one => simpa [matchCount] using h₁
  | more n ih ih' =>
    apply (h n).trans
    calc
      _ ≤ L * ((matchCount (n + 1) : ℝ) * L ^ (n + 1)) +
          (n + 1 : ℝ) * L ^ 2 * ((matchCount n : ℝ) * L ^ n) :=
        add_le_add (mul_le_mul_of_nonneg_left ih' hL)
          (mul_le_mul_of_nonneg_left ih (by positivity))
      _ = _ := by rw [matchCount]; push_cast; ring

end SharpLines

#print axioms SharpLines.partner_orthogonal
#print axioms SharpLines.pair_norm
#print axioms SharpLines.pair_scale
#print axioms SharpLines.sum_products
#print axioms SharpLines.one_block
#print axioms SharpLines.matching_blocks
#print axioms SharpLines.zero_atom
#print axioms SharpLines.both_zero_atoms
#print axioms SharpLines.erase_sum
#print axioms SharpLines.off_diagonal
#print axioms SharpLines.matchCount
#print axioms SharpLines.matching_majorant
