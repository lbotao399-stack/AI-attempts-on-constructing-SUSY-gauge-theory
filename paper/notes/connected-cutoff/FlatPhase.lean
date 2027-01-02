import FlatEdge
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Star.BigOperators

/-! # Positive phase factors and their uniform perturbations

Each linear factor contributes the previous quadratic form and a copy
with reweighted test coefficients. The reverse phase uses the conjugate
sample. No unit norm condition is needed until the diagonal identity.
-/

namespace Paper.Reflection
open scoped ComplexOrder
noncomputable section

variable {ι α : Type*}

/-- Finite product over the spatial modes, with both color channels. -/
def flatPhase (s : Finset α) (t : α → ℝ) (z : ι → ℂ) (j k : ι) : ℂ :=
  ∏ p ∈ s, (((1 + (t p : ℂ) * (z j * star (z k))) *
             (1 + (t p : ℂ) * (z k * star (z j)))) /
              (1 + (t p : ℂ))^2)^2

theorem flat_phase_diag (s : Finset α) (t : α → ℝ) (ht : ∀ p ∈ s, 0 ≤ t p)
    (z : ι → ℂ) (hz : ∀ j, ‖z j‖ = 1) (j : ι) :
    flatPhase s t z j j = 1 := by
  have hu : z j * star (z j) = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hz, one_pow,
      Complex.ofReal_one]
  unfold flatPhase
  refine Finset.prod_eq_one fun p hp => ?_
  have hd : (1 + (t p : ℂ)) ≠ 0 := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_add]
    exact Complex.ofReal_ne_zero.mpr (ne_of_gt (add_pos_of_pos_of_nonneg one_pos (ht p hp)))
  rw [hu, mul_one, ← pow_two, div_self (pow_ne_zero 2 hd), one_pow]

theorem flat_phase_norm (s : Finset α) (t : α → ℝ) (ht : ∀ p ∈ s, 0 ≤ t p)
    (z : ι → ℂ) (hz : ∀ j, ‖z j‖ = 1) (j k : ι) : ‖flatPhase s t z j k‖ ≤ 1 := by
  unfold flatPhase
  rw [norm_prod]
  refine Finset.prod_le_one (fun _ _ => norm_nonneg _) fun p hp => ?_
  have hi := ht p hp
  have hm (a b : ι) : ‖1 + (t p:ℂ) * (z a * star (z b))‖ ≤ 1+t p := by
    refine (norm_add_le _ _).trans_eq ?_
    rw [norm_one,norm_mul,norm_mul,norm_star,hz,hz,Complex.norm_real,
      Real.norm_of_nonneg hi,mul_one,mul_one]
  rw [norm_pow,norm_div,norm_mul,norm_pow,← Complex.ofReal_one,← Complex.ofReal_add,
    Complex.norm_real,Real.norm_of_nonneg (by positivity : 0 ≤ 1+t p)]
  apply pow_le_one₀ (by positivity)
  rw [div_le_iff₀ (by positivity : 0 < (1+t p)^2), one_mul, pow_two]
  exact mul_le_mul (hm j k) (hm k j) (norm_nonneg _) (by positivity)

variable [Fintype ι]

private def PhasePositive (K : ι → ι → ℂ) : Prop :=
  ∀ c : ι → ℂ, 0 ≤ ∑ j, ∑ k, c j * star (c k) * K j k

private theorem phase_step {K : ι → ι → ℂ} (h : PhasePositive K)
    (z : ι → ℂ) {a : ℝ} (ha : 0 ≤ a) :
    PhasePositive (fun j k => K j k * (1 + (a : ℂ) * (z j * star (z k)))) := by
  intro c
  have he := add_nonneg (h c) (mul_nonneg (Complex.zero_le_real.mpr ha)
    (h (fun j => c j * z j)))
  refine he.trans_eq ?_
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib, star_mul]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  ring

private theorem phase_factor {K : ι → ι → ℂ} (h : PhasePositive K)
    (z : ι → ℂ) {a : ℝ} (ha : 0 ≤ a) :
    PhasePositive (fun j k =>
      (((1 + (a : ℂ) * (z j * star (z k))) * (1 + (a : ℂ) * (z k * star (z j)))) /
        (1 + (a : ℂ))^2)^2 * K j k) := by
  have h₁ := phase_step h z ha
  have h₂ := phase_step h₁ (fun j => star (z j)) ha
  have h₃ := phase_step h₂ z ha
  have h₄ := phase_step h₃ (fun j => star (z j)) ha
  intro c
  have hr : 0 ≤ ((1 + a)^4)⁻¹ := by positivity
  refine (mul_nonneg (Complex.zero_le_real.mpr hr) (h₄ c)).trans_eq ?_
  simp only [Finset.mul_sum, star_star, Complex.ofReal_inv, Complex.ofReal_pow,
    Complex.ofReal_add, Complex.ofReal_one, div_eq_mul_inv, ← inv_pow]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  ring

/-- Positive semidefiniteness holds even for samples off the unit circle. -/
theorem flat_phase_nonneg (s : Finset α) (t : α → ℝ) (ht : ∀ p ∈ s, 0 ≤ t p)
    (z : ι → ℂ) (c : ι → ℂ) :
    0 ≤ ∑ j, ∑ k, c j * star (c k) * flatPhase s t z j k := by
  classical
  suffices h : PhasePositive (flatPhase s t z) from h c
  induction s using Finset.induction_on with
  | empty =>
      intro d
      simpa only [flatPhase, Finset.prod_empty, mul_one, star_sum, Finset.sum_mul_sum]
        using mul_star_self_nonneg (∑ j, d j)
  | @insert p s hp ih =>
      have hs := ih (fun q hq => ht q (Finset.mem_insert_of_mem hq))
      have h := phase_factor hs z (ht p (Finset.mem_insert_self p s))
      intro d
      simpa only [flatPhase, Finset.prod_insert hp] using h d

/-- Sup norm control of the difference of two sampled kernels. -/
theorem flat_quadratic_error {K L : ι → ι → ℂ} {ε : ℝ}
    (h : ∀ j k, ‖K j k - L j k‖ ≤ ε) (c : ι → ℂ) :
    ‖(∑ j, ∑ k, c j * star (c k) * K j k) -
      (∑ j, ∑ k, c j * star (c k) * L j k)‖ ≤ ε * (∑ j, ‖c j‖)^2 := by
  simp only [← Finset.sum_sub_distrib, ← mul_sub]
  calc
    _ ≤ ∑ j, ∑ k, ‖c j * star (c k) * (K j k - L j k)‖ :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => norm_sum_le _ _)
    _ ≤ ∑ j, ∑ k, ε * (‖c j‖ * ‖c k‖) := by
      refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => ?_
      rw [norm_mul, norm_mul, norm_star, mul_comm ε]
      exact mul_le_mul_of_nonneg_left (h j k) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    _ = _ := by rw [pow_two, Finset.sum_mul_sum]; simp only [Finset.mul_sum]

/-- A perturbation of the phase product can only produce a negative
real part at the scale of its entrywise error times the squared test mass. -/
theorem flat_phase_perturb (s : Finset α) (t : α → ℝ) (ht : ∀ p ∈ s, 0 ≤ t p)
    (z : ι → ℂ) (K : ι → ι → ℂ) {ε : ℝ}
    (h : ∀ j k, ‖K j k - flatPhase s t z j k‖ ≤ ε) (c : ι → ℂ) :
    -ε * (∑ j, ‖c j‖)^2 ≤ (∑ j, ∑ k, c j * star (c k) * K j k).re := by
  have hp := (Complex.nonneg_iff.mp (flat_phase_nonneg s t ht z c)).1
  have he := (Complex.abs_re_le_norm _).trans (flat_quadratic_error h c)
  rw [Complex.sub_re] at he
  linarith only [hp, (abs_le.mp he).1]

end
end Paper.Reflection
