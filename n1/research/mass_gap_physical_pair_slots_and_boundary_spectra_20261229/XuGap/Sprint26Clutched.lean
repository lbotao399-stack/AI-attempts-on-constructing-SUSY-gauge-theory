import XuGap.Sprint26FourZero
import XuGap.Sprint26SampleGram

/-!
# Clutched samples, with full-kernel upper count

The sampled columns are the inputs J_n v_i before any orthonormalization.
Only the opposite spin and the full kernel need upper exclusion tests.
The public continuum estimates supplying these finite hypotheses are
identified separately in the source notes.
-/
noncomputable section
namespace XuGap.Sprint26
open scoped InnerProductSpace
open Submodule Module
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

open scoped BigOperators
variable {P F : Submodule ℂ E} {v : Fin 4 → E} {r c β : ℝ}

/-- The full-kernel upper count is enough. No occupied rank, exact kernel
basis, separate plus gap, or precomputed projected Gram is an input. -/
theorem clutched_samples (hc : 0 < c) (hc1 : c ≤ 1)
    (opp : ∀ w ∈ Pᗮ, c * ‖w‖ ≤ ‖pr Fᗮ w‖)
    (upper : finrank ℂ (LinearMap.ker (overlap P F)) ≤ 4)
    (hr : 0 ≤ r) (hb : 0 ≤ β)
    (gram : ∀ i j, ‖(if i = j then (1:ℂ) else 0) - ⟪v i,v j⟫_ℂ‖ ≤ r)
    (res : ∀ i, ‖overlap P F (v i)‖ ≤ β)
    (small : 4 * (r + (β/c)^2) < 1) :
    let K := Fᗮ ⊓ P
    let u := fun i => pr K (v i)
    F ⊓ Pᗮ = ⊥ ∧ LinearMap.ker (overlap P F) = K ∧ finrank ℂ K = 4 ∧
    finrank ℂ F + 4 = finrank ℂ P ∧ span ℂ (Set.range u) = K ∧
    (∀ i, ‖v i - u i‖ ≤ β/c) ∧
    (∀ i j, ‖(if i = j then (1:ℂ) else 0) - ⟪u i,u j⟫_ℂ‖ ≤ r + (β/c)^2) ∧
    (∀ a : Fin 4 → ℂ, (1 - 4 * (r + (β/c)^2)) * (∑ i, ‖a i‖^2) ≤ ‖∑ i, a i • u i‖^2) := by
  obtain ⟨k, g⟩ := overlap_full_gap hc hc1 opp
  rw [← k] at g
  have h := sampled_projection_entries hc hb g gram res
  rw [k] at h upper
  have nn := add_nonneg hr (sq_nonneg (β/c))
  have scale : (Fintype.card (Fin 4) : ℝ) * (r + (β/c)^2) < 1 := by
    simpa using small
  have rank := sample_rank nn scale h
  rw [Fintype.card_fin] at rank
  have inc : span ℂ (Set.range fun i => pr (Fᗮ ⊓ P) (v i)) ≤ Fᗮ ⊓ P := by
    apply span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact pr_mem _ _
  have dim := Submodule.finrank_mono inc
  have count : finrank ℂ ↥(Fᗮ ⊓ P) = 4 := by omega
  have zero := full_minus hc opp
  have ind := signed_index P F
  rw [zero, finrank_bot, count] at ind
  refine ⟨zero, k, count, by omega, Submodule.eq_of_le_of_finrank_eq inc (rank.trans count.symm),
    fun i => ?_, h, fun a => ?_⟩
  · have m := (kernel_residual g (v i)).trans (res i)
    rw [k, pr_other] at m
    rw [le_div_iff₀ hc, mul_comm]
    exact m
  · simpa using sample_quadratic nn h a

/-- A no-five test on the reference stencil need only use its actual
comparison error, since a new kernel vector has zero residual for D_F. -/
theorem no_five {T : E →ₗ[ℂ] E} {e : ℝ}
    (diff : ∀ x, ‖overlap P F x - T x‖ ≤ e * ‖x‖)
    (test : ∀ W : Submodule ℂ E, (∀ x ∈ W, ‖T x‖ ≤ e * ‖x‖) → finrank ℂ W ≤ 4) :
    finrank ℂ (LinearMap.ker (overlap P F)) ≤ 4 := by
  apply test
  intro x hx
  have t := diff x
  rwa [LinearMap.mem_ker.mp hx, zero_sub, norm_neg] at t

theorem stencil_opposite {T : E →ₗ[ℂ] E} {e : ℝ}
    (diff : ∀ x, ‖overlap P F x - T x‖ ≤ e * ‖x‖)
    (test : ∀ x ∈ Pᗮ, (c+e) * ‖x‖ ≤ ‖T x‖) :
    ∀ x ∈ Pᗮ, c * ‖x‖ ≤ ‖pr Fᗮ x‖ := by
  intro x hx
  have t := norm_sub_le (overlap P F x) (overlap P F x - T x)
  rw [sub_sub_cancel, overlap_minus hx] at t
  linarith only [t, diff x, test x hx]

theorem stencil_residual {T : E →ₗ[ℂ] E} {e a : ℝ}
    (diff : ∀ x, ‖overlap P F x - T x‖ ≤ e * ‖x‖)
    (res : ∀ i, ‖T (v i)‖ + e * ‖v i‖ ≤ a) :
    ∀ i, ‖overlap P F (v i)‖ ≤ a := by
  intro i
  have t := norm_sub_le (T (v i)) (T (v i) - overlap P F (v i))
  rw [sub_sub_cancel, norm_sub_rev] at t
  linarith only [t, res i, diff (v i)]

/-- Equation (3) on four continuum zero sections and the Section 3 opposite
floor yield an explicit finite threshold and an entrywise bound. -/
theorem clutched_scale {n κ B : ℝ} (hn : 0 < n) (hk : 0 < κ) (hk1 : κ ≤ n)
    (hB : 0 ≤ B) (hr : 0 ≤ r)
    (opp : ∀ w ∈ Pᗮ, κ/n * ‖w‖ ≤ ‖pr Fᗮ w‖)
    (upper : finrank ℂ (LinearMap.ker (overlap P F)) ≤ 4)
    (gram : ∀ i j, ‖(if i = j then (1:ℂ) else 0) - ⟪v i,v j⟫_ℂ‖ ≤ r)
    (res : ∀ i, ‖overlap P F (v i)‖ ≤ B/n^2)
    (small : 4 * (r + (B/(κ*n))^2) < 1) :
    let K := Fᗮ ⊓ P
    let u := fun i => pr K (v i)
    finrank ℂ K = 4 ∧ span ℂ (Set.range u) = K ∧
    (∀ i, ‖v i - u i‖ ≤ B/(κ*n)) ∧
    (∀ i j, ‖(if i = j then (1:ℂ) else 0) - ⟪u i,u j⟫_ℂ‖ ≤ r + (B/(κ*n))^2) := by
  have e : B/n^2 / (κ/n) = B/(κ*n) := by field_simp; ring
  rw [← e] at small ⊢
  obtain ⟨_, _, a, _, b, q, l, _⟩ := clutched_samples (div_pos hk hn)
    ((div_le_one hn).mpr hk1) opp upper hr (div_nonneg hB (sq_nonneg n)) gram res small
  exact ⟨a, b, q, l⟩

end XuGap.Sprint26
end

#print axioms XuGap.Sprint26.clutched_samples
#print axioms XuGap.Sprint26.no_five
#print axioms XuGap.Sprint26.stencil_opposite
#print axioms XuGap.Sprint26.stencil_residual
#print axioms XuGap.Sprint26.clutched_scale
