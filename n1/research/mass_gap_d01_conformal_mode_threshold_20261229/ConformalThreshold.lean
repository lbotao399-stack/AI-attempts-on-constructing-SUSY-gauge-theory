import Mathlib

/-!
Finite algebra used in threshold.md and windows.md: the sharp spin constant, the two-point
identity, the constants, the exclusion of low levels and the eight-slot split.
The lattice estimates themselves are written mathematics.
-/

open Finset Complex ComplexConjugate
open scoped InnerProductSpace

namespace ConformalThreshold

/-- `⟨ψ_i, J_a ψ_j⟩` for the spin-one generators `(J_a)_{bc} = -i ε_{abc}`. -/
noncomputable def color (ψ : Fin 2 → Fin 3 → ℂ) (i j : Fin 2) (a : Fin 3) : ℂ :=
  -I * (conj (ψ i (a + 1)) * ψ j (a + 2) - conj (ψ i (a + 2)) * ψ j (a + 1))

/-- `M_{ka} = ⟨ψ, σ_k ⊗ J_a ψ⟩`. -/
noncomputable def spin (ψ : Fin 2 → Fin 3 → ℂ) (k a : Fin 3) : ℂ :=
  ![color ψ 0 1 a + color ψ 1 0 a, -I * color ψ 0 1 a + I * color ψ 1 0 a,
    color ψ 0 0 a - color ψ 1 1 a] k

/-- Real part of the color density matrix. -/
noncomputable def density (ψ : Fin 2 → Fin 3 → ℂ) (b c : Fin 3) : ℝ :=
  ∑ i, (conj (ψ i b) * ψ i c).re

noncomputable def mass (ψ : Fin 2 → Fin 3 → ℂ) : ℝ := ∑ b, density ψ b b

theorem spin_real (ψ : Fin 2 → Fin 3 → ℂ) (k a : Fin 3) : (spin ψ k a).im = 0 := by
  fin_cases k <;> fin_cases a <;> simp [spin, color] <;> ring

theorem spin_identity (ψ : Fin 2 → Fin 3 → ℂ) :
    ∑ k, ∑ a, (spin ψ k a).re ^ 2 = 2 * mass ψ ^ 2 - 2 * ∑ b, ∑ c, density ψ b c ^ 2 := by
  simp [spin, color, mass, density, Fin.sum_univ_three, Fin.sum_univ_two]
  ring

theorem trace_bound (r : Fin 3 → Fin 3 → ℝ) :
    (∑ b, r b b) ^ 2 ≤ 3 * ∑ b, ∑ c, r b c ^ 2 := by
  simp only [Fin.sum_univ_three]
  nlinarith [sq_nonneg (r 0 0 - r 1 1), sq_nonneg (r 1 1 - r 2 2), sq_nonneg (r 0 0 - r 2 2),
    sq_nonneg (r 0 1), sq_nonneg (r 0 2), sq_nonneg (r 1 0), sq_nonneg (r 1 2),
    sq_nonneg (r 2 0), sq_nonneg (r 2 1)]

/-- The sharp constant `4/3`. -/
theorem spin_bound (ψ : Fin 2 → Fin 3 → ℂ) :
    ∑ k, ∑ a, (spin ψ k a).re ^ 2 ≤ 4 / 3 * mass ψ ^ 2 := by
  rw [spin_identity]
  have := trace_bound (density ψ)
  have h : mass ψ = ∑ b, density ψ b b := rfl
  rw [h]
  linarith

/-- The two-point identity (6). -/
theorem two_point {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (a b : E) (s t : ℝ) :
    ⟪t • b - s • a, b - a⟫_ℝ =
      (s + t) / 2 * ‖b - a‖ ^ 2 + (t - s) / 2 * (‖b‖ ^ 2 - ‖a‖ ^ 2) := by
  have h : ‖b - a‖ ^ 2 = ‖b‖ ^ 2 - 2 * ⟪b, a⟫_ℝ + ‖a‖ ^ 2 := norm_sub_sq_real b a
  rw [h, inner_sub_left, inner_sub_right, inner_sub_right, real_inner_smul_left,
    real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_comm b a]
  ring

/-- `(3/2) S / c = 3π` with `S = 8π/√6`, `c = √(8/3)`. -/
theorem constant : 3 / 2 * (8 * Real.pi / √6) / √(8 / 3) = 3 * Real.pi := by
  have h : √6 * √(8 / 3) = 4 := by
    rw [← Real.sqrt_mul (by norm_num), show (6 * (8 / 3) : ℝ) = 4 ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  calc 3 / 2 * (8 * Real.pi / √6) / √(8 / 3) = 12 * Real.pi / (√6 * √(8 / 3)) := by
        rw [← div_div]; ring
    _ = 3 * Real.pi := by rw [h]; ring

/-- The recursion (10) and the a priori growth bound exclude `m 1 > 2 a`. -/
theorem levels (m : ℕ → ℝ) (β θ ν a K : ℝ) (I : ℕ) (hI : 1 ≤ I) (hθ : 0 < θ) (hν : 1 ≤ ν)
    (small : 4 * ν * θ ≤ β) (one : 1 ≤ m 1)
    (step : ∀ i, 1 ≤ i → i < I → β * m i ≤ β * a + θ * m (i + 1))
    (top : m I ≤ K * ν ^ I) (long : K * ν < 2 ^ (I - 1)) : m 1 ≤ 2 * a := by
  by_contra hc
  push_neg at hc
  have hν0 : 0 < ν := by linarith
  have hβ : 0 < β := lt_of_lt_of_le (by positivity) small
  have key : ∀ i, 1 ≤ i → i ≤ I → 2 * a < m i ∧ (2 * ν) ^ (i - 1) ≤ m i ∧ 0 < m i := by
    intro i hi
    induction i, hi using Nat.le_induction with
    | base => intro _; exact ⟨hc, by simpa using one, by linarith⟩
    | succ n hn ih =>
      intro hnI
      obtain ⟨h1, h2, hpos⟩ := ih (by omega)
      have hs := step n hn (by omega)
      have hhalf : β * m n / 2 ≤ θ * m (n + 1) := by nlinarith
      have hgrow : 2 * ν * m n ≤ m (n + 1) := by
        have : θ * (2 * ν * m n) ≤ θ * m (n + 1) := by nlinarith
        exact le_of_mul_le_mul_left this hθ
      have hmono : m n ≤ m (n + 1) := by nlinarith
      refine ⟨by linarith, ?_, by linarith⟩
      calc (2 * ν) ^ (n + 1 - 1) = 2 * ν * (2 * ν) ^ (n - 1) := by
            rw [Nat.add_sub_cancel, ← pow_succ']; congr 1; omega
        _ ≤ 2 * ν * m n := by gcongr
        _ ≤ m (n + 1) := hgrow
  have h := (key I hI le_rfl).2.1
  have hsplit : ν ^ I = ν ^ (I - 1) * ν := by rw [← pow_succ]; congr 1; omega
  have hp : 0 < ν ^ (I - 1) := by positivity
  rw [mul_pow] at h
  rw [hsplit] at top
  nlinarith

/-- A split `m = p + (m - p)` with at most `l` on either side. -/
def Legal (m l p : ℕ) : Prop := p ≤ m ∧ p ≤ l ∧ m - p ≤ l

variable {ι : Type*} [DecidableEq ι]

/-- Any roster splits legally with surplus at most one on the first side. -/
theorem halves (s : Finset ι) (m l : ι → ℕ) (cap : ∀ i ∈ s, m i ≤ 2 * l i) :
    ∃ u : ι → ℕ, (∀ i ∈ s, Legal (m i) (l i) (u i)) ∧ ∑ i ∈ s, u i = (∑ i ∈ s, m i + 1) / 2 := by
  induction s using Finset.induction_on with
  | empty => exact ⟨m, by simp⟩
  | @insert c s hc ih =>
    obtain ⟨v, hv, hsum⟩ := ih fun i hi => cap i (mem_insert_of_mem hi)
    have h0 := cap c (mem_insert_self c s)
    refine ⟨Function.update v c ((m c + ∑ i ∈ s, m i + 1) / 2 - ∑ i ∈ s, v i), ?_, ?_⟩
    · intro i hi
      by_cases h : i = c
      · subst h; simp only [Function.update_self, Legal]; omega
      · rw [Function.update_of_ne h]; exact hv i ((mem_insert.mp hi).resolve_left h)
    · have same : ∑ i ∈ s, Function.update v c
          ((m c + ∑ i ∈ s, m i + 1) / 2 - ∑ i ∈ s, v i) i = ∑ i ∈ s, v i :=
        sum_congr rfl fun i hi => Function.update_of_ne (ne_of_mem_of_not_mem hi hc) _ v
      rw [sum_insert hc, sum_insert hc, Function.update_self, same]
      omega

/-- Eight slots without kernel: four positive pairs and one selected height `c`. Either the
degrees are (6,2) with `c` in the first factor, or (4,4) with `c` in both. -/
theorem eight_slots (s : Finset ι) (m l : ι → ℕ) (cap : ∀ i ∈ s, m i ≤ 2 * l i)
    (four : ∑ i ∈ s, m i = 4) (c : ι) (hc : c ∈ s) (pos : 0 < m c) :
    ∃ u : ι → ℕ, (∀ i ∈ s, Legal (m i) (l i) (u i)) ∧
      ((∑ i ∈ s, u i = 3 ∧ 0 < u c) ∨ (∑ i ∈ s, u i = 2 ∧ 0 < u c ∧ 0 < m c - u c)) := by
  obtain ⟨v, hv, hsum⟩ := halves (s.erase c) m l fun i hi => cap i (mem_of_mem_erase hi)
  have h0 := cap c hc
  have ht : m c + ∑ i ∈ s.erase c, m i = 4 := by rw [add_sum_erase s m hc, four]
  have build : ∀ p, Legal (m c) (l c) p →
      (∀ i ∈ s, Legal (m i) (l i) (Function.update v c p i)) ∧
      ∑ i ∈ s, Function.update v c p i = p + ∑ i ∈ s.erase c, v i := by
    intro p hp
    constructor
    · intro i hi
      by_cases h : i = c
      · subst h; rwa [Function.update_self]
      · rw [Function.update_of_ne h]; exact hv i (mem_erase.mpr ⟨h, hi⟩)
    · rw [← add_sum_erase s _ hc, Function.update_self,
        sum_congr rfl fun i hi => Function.update_of_ne (ne_of_mem_erase hi) _ v]
  by_cases h2 : m c = 2 ∧ 2 ≤ l c
  · obtain ⟨b1, b2⟩ := build 2 (by unfold Legal; omega)
    exact ⟨_, b1, Or.inl ⟨by rw [b2]; omega, by simp⟩⟩
  · obtain ⟨b1, b2⟩ := build ((m c + 1) / 2) (by unfold Legal; omega)
    refine ⟨_, b1, ?_⟩
    rw [b2, Function.update_self]
    omega

end ConformalThreshold

#print axioms ConformalThreshold.spin_real
#print axioms ConformalThreshold.spin_identity
#print axioms ConformalThreshold.spin_bound
#print axioms ConformalThreshold.two_point
#print axioms ConformalThreshold.constant
#print axioms ConformalThreshold.levels
#print axioms ConformalThreshold.halves
#print axioms ConformalThreshold.eight_slots
