-- SPDX-License-Identifier: Apache-2.0
import YM.Branch.Synchronize
import Mathlib.Tactic

set_option autoImplicit false
noncomputable section
namespace OctoberRecovery

/-- Removing the common centroid by subtracting the center feedback bounds
    the transverse error of every normalized minimizing frame. -/
theorem transverse_feedback {E ι τ : Type*} [NormedRing E] [NormedAlgebra ℝ E]
    [Fintype ι] [Fintype τ] (root : ι) (t : E) (b : ι → E)
    (site : τ → ι) (w : τ → ℝ) (err : ι → τ → E) (scale : ι → ℝ) (s : ℝ)
    (hw : ∀ j, 0 ≤ w j) (hw1 : ∑ j, w j = 1)
    (hroot : b root = 1) (hb : ∀ x, ‖b x‖ ≤ 1)
    (he : ∀ x j, ‖err x j‖ ≤ 1/1024)
    (ht : ∀ x j, ‖err x j * t - t * err x j‖ ≤ s)
    (hs : 0 ≤ s) (hscale : ∀ x, 3/4 ≤ scale x)
    (hfeedback : ∀ x, scale x • b x = ∑ j, w j • (b (site j) * (1 + err x j))) :
    ∀ x, ‖b x * t - t * b x‖ ≤ 3*s := by
  classical
  let D : E →ₗ[ℝ] E :=
    { toFun := fun u => u*t-t*u
      map_add' := by intro u v; noncomm_ring
      map_smul' := by intro r u; simp [smul_sub] }
  have dprod (u v : E) : D (u*v) = u * D v + D u * v := by
    change u*v*t-t*(u*v) = u*(v*t-t*v)+(u*t-t*u)*v
    noncomm_ring
  let common : E := ∑ j, w j • D (b (site j))
  let perturb (x : ι) : E := ∑ j, w j • D (b (site j) * err x j)
  have eqn (x : ι) : scale x • D (b x) = common + perturb x := by
    have h := congrArg D (hfeedback x)
    simpa [common, perturb, mul_add, Finset.sum_add_distrib, smul_add] using h
  have dr : D (b root) = 0 := by simp [D, hroot]
  have center : common = -perturb root := by
    have hh := eqn root
    rw [dr, smul_zero] at hh
    exact eq_neg_of_add_eq_zero_left hh.symm
  obtain ⟨a, -, ha⟩ := Finset.exists_max_image Finset.univ
    (fun i => ‖D (b i)‖) ⟨root, Finset.mem_univ root⟩
  have hm (x : ι) : ‖D (b x)‖ ≤ ‖D (b a)‖ := ha x (Finset.mem_univ x)
  have pert (x : ι) : ‖perturb x‖ ≤ s + ‖D (b a)‖ / 1024 := by
    have per (j : τ) : ‖D (b (site j) * err x j)‖ ≤ s + ‖D (b a)‖ / 1024 := by
      rw [dprod]
      apply (norm_add_le _ _).trans
      have h1 := (norm_mul_le (b (site j)) (D (err x j))).trans
        (mul_le_mul (hb _) (ht x j) (norm_nonneg _) (by norm_num))
      have h2 := (norm_mul_le (D (b (site j))) (err x j)).trans
        (mul_le_mul (hm _) (he x j) (norm_nonneg _) (norm_nonneg _))
      linarith
    calc
      ‖perturb x‖ ≤ ∑ j, ‖w j • D (b (site j) * err x j)‖ := norm_sum_le _ _
      _ ≤ ∑ j, w j * (s + ‖D (b a)‖ / 1024) := by
        apply Finset.sum_le_sum
        intro j _
        rw [norm_smul, Real.norm_of_nonneg (hw j)]
        exact mul_le_mul_of_nonneg_left (per j) (hw j)
      _ = _ := by rw [← Finset.sum_mul, hw1, one_mul]
  have last : scale a * ‖D (b a)‖ ≤ 2*(s + ‖D (b a)‖ / 1024) := by
    have h := congrArg norm (eqn a)
    rw [norm_smul, Real.norm_of_nonneg (by linarith [hscale a]), center] at h
    calc
      _ = _ := h
      _ ≤ ‖-perturb root‖ + ‖perturb a‖ := norm_add_le _ _
      _ ≤ _ := by rw [norm_neg]; linarith [pert root, pert a]
  have floor := mul_le_mul_of_nonneg_right (hscale a) (norm_nonneg (D (b a)))
  intro x
  exact (hm x).trans (by linarith)

#print axioms transverse_feedback
end OctoberRecovery
