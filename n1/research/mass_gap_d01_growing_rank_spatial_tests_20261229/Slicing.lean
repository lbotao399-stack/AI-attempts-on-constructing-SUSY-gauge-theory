import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity


noncomputable section
namespace Overlap.Spatial
set_option maxHeartbeats 1000000

open Finset

variable {ι κ δ : Type*}

/-- Bind the last-coordinate cost at all earlier coordinates. -/
theorem slice_bound (s : Finset ι) (J : Finset κ) (A : ℝ)
    (t : κ → ℂ) (u : ι → κ → ℝ) (b : κ → ℝ)
    (near : ∀ j ∈ J, b j ≤ ∑ i ∈ s, u i j)
    (localize : ∀ i ∈ s, (∑ j ∈ J, u i j * ‖t j‖^2) ≤ A * ∑ j ∈ J, ‖t j‖^2) :
    (∑ j ∈ J, b j * ‖t j‖^2) ≤ (s.card * A) * ∑ j ∈ J, ‖t j‖^2 := by
  calc
    _ ≤ ∑ j ∈ J, (∑ i ∈ s, u i j) * ‖t j‖^2 :=
      sum_le_sum fun j hj => mul_le_mul_of_nonneg_right (near j hj) (sq_nonneg _)
    _ = ∑ i ∈ s, ∑ j ∈ J, u i j * ‖t j‖^2 := by
      simp only [sum_mul]
      rw [sum_comm]
    _ ≤ ∑ _i ∈ s, A * ∑ j ∈ J, ‖t j‖^2 := sum_le_sum localize
    _ = _ := by rw [sum_const,nsmul_eq_mul,mul_assoc]

/-- Earlier weights may depend on the prefix, with no dependence on
the last coordinate. The phases can still couple the entire tuple. -/
theorem collapse (s : Finset ι) (I : Finset δ) (J : Finset κ) (A : ℝ)
    (t : δ → κ → ℂ) (u : δ → ι → κ → ℝ) (b : δ → κ → ℝ) (w : δ → ℝ)
    (wp : ∀ x ∈ I, 0 ≤ w x)
    (near : ∀ x ∈ I, ∀ j ∈ J, b x j ≤ ∑ i ∈ s, u x i j)
    (loc : ∀ x ∈ I, ∀ i ∈ s, (∑ j ∈ J, u x i j * ‖t x j‖^2) ≤
        A * ∑ j ∈ J, ‖t x j‖^2) :
    (∑ x ∈ I, w x * ∑ j ∈ J, b x j * ‖t x j‖^2) ≤
      (s.card * A) * ∑ x ∈ I, w x * ∑ j ∈ J, ‖t x j‖^2 := by
  rw [mul_sum]
  apply sum_le_sum
  intro x hx
  rw [mul_left_comm (s.card * A)]
  exact mul_le_mul_of_nonneg_left
    (slice_bound s J A (t x) (u x) (b x) (near x hx) (loc x hx)) (wp x hx)

theorem align_phase (z : ℂ) : ∃ t : ℂ, ‖t‖ ≤ 1 ∧ t*z = (‖z‖ : ℂ) := by
  by_cases hz : z = 0
  · subst z
    exact ⟨0, by simp⟩
  refine ⟨(‖z‖ : ℂ)/z, ?_, div_mul_cancel₀ _ hz⟩
  rw [norm_div, Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _),
    div_self (norm_ne_zero_iff.mpr hz)]

/-- Exact duality followed by weighted Cauchy. The height set need
not be bounded in size and repetitions have not been discarded. -/
theorem tensor_variation (s : Finset ι) (J : Finset κ)
    (a : κ → ℂ) (v : ι → κ → ℂ) (w : κ → ℝ) (B : ℝ)
    (wp : ∀ j ∈ J, 0 < w j)
    (dual : ∀ t : ι → ℂ, (∀ i ∈ s, ‖t i‖ ≤ 1) →
      (∑ j ∈ J, (‖∑ i ∈ s, t i * v i j‖ / w j)^2) ≤ B) :
    (∑ i ∈ s, ‖∑ j ∈ J, a j * v i j‖)^2 ≤
      (∑ j ∈ J, (w j * ‖a j‖)^2) * B := by
  choose t tc ht using fun i => align_phase (∑ j ∈ J, a j * v i j)
  let K := fun j => ∑ i ∈ s, t i * v i j
  have he : (∑ j ∈ J, a j * K j) = ((∑ i ∈ s, ‖∑ j ∈ J, a j * v i j‖ : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    simp only [K,mul_sum]
    rw [sum_comm]
    refine sum_congr rfl ?_
    intro i _
    rw [← ht i,mul_sum]
    exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
  have hs : (∑ i ∈ s, ‖∑ j ∈ J, a j * v i j‖) ≤
      ∑ j ∈ J, w j * ‖a j‖ * (‖K j‖ / w j) := by
    have h := norm_sum_le J (fun j => a j * K j)
    rw [he,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (sum_nonneg fun _ _ => norm_nonneg _)] at h
    refine h.trans_eq (sum_congr rfl ?_)
    intro j hj
    rw [norm_mul,mul_comm (w j),mul_assoc,mul_div_cancel₀ _ (wp j hj).ne']
  have cs := sum_mul_sq_le_sq_mul_sq J (fun j => w j * ‖a j‖) (fun j => ‖K j‖ / w j)
  exact (pow_le_pow_left₀ (sum_nonneg fun _ _ => norm_nonneg _) hs 2).trans
    (cs.trans (mul_le_mul_of_nonneg_left (dual t fun i _ => tc i)
      (sum_nonneg fun _ _ => sq_nonneg _)))

#print axioms Overlap.Spatial.slice_bound
#print axioms Overlap.Spatial.collapse
#print axioms Overlap.Spatial.align_phase
#print axioms Overlap.Spatial.tensor_variation

end Overlap.Spatial
