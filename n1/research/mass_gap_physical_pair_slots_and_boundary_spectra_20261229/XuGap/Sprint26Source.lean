import XuGap.Sprint26CriticalPlane
import XuGap.Sprint26FullKernel
import XuGap.Sprint26Magnetic

/-!
# Direct finite interfaces

The first input format follows MagneticGrid.BothTrials and BandCount at
the single configuration U. The second follows the direct clutched chart
with the two actual stencil comparisons. These are separate interfaces.
-/
noncomputable section
namespace XuGap.Sprint26
open scoped InnerProductSpace
open Submodule Module
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

variable {A B P F : Submodule ℂ E} {n t ε a η : ℝ}

/-- BothTrials.band_action, once band_graph supplies the projection on fields. -/
theorem band_binding (P F : Submodule ℂ E) (M D : E →ₗ[ℂ] E)
    (proj : ∀ x, (F.orthogonalProjection x : E) = M x)
    (action : ∀ x, D x = P.reflection (M x - (x - pr P x))) :
    D = overlap P F := by
  have hm : pr F = M := LinearMap.ext proj
  apply LinearMap.ext
  intro x
  rw [action, ← hm, overlap_apply, pr_other P (pr Fᗮ x), pr_other F, reflection_apply]
  change 2 • pr P (pr F x - (x - pr P x)) - _ = _
  rw [map_sub, map_sub, pr_self (pr_mem P x), map_sub, two_smul]
  abel

/-- Slot for d.F after direct_trials, complement_both and base_rank.
The low estimate still has the original a+η and the price is dimensionless. -/
theorem band_count_input (M D : E →ₗ[ℂ] E)
    (proj : ∀ x, (F.orthogonalProjection x : E) = M x)
    (action : ∀ x, D x = P.reflection (M x - (x - pr P x)))
    (hn : 1 ≤ n) (ht : 0 ≤ t) (he : 0 < ε) (he1 : ε ≤ 1/4)
    (small : 12*(ε+32*t)*t ≤ ε) (price : n*(a+η) ≤ t) (plus : A ≤ P) (minus : B ≤ Pᗮ)
    (six : finrank ℂ A = 6) (index : finrank ℂ F + 4 = finrank ℂ P)
    (highA : ∀ w ∈ Aᗮ ⊓ P, ‖w‖ ≤ 6*n*‖M w‖)
    (highB : ∀ w ∈ Bᗮ ⊓ Pᗮ, ‖w‖ ≤ 6*n*‖w - M w‖)
    (lowB : ∀ b ∈ B, ‖b - M b‖ ≤ (a+η)*‖b‖)
    (lowA : ∀ p ∈ A, ‖M p‖ ≤ (a+η)*‖p‖)
    (signal : ∀ b ∈ B, ∀ r : ℝ, (∀ p ∈ A, n * ‖⟪p, D b⟫_ℂ‖ ≤ r * ‖p‖) →
      ε * ‖b‖ ≤ 32*r) :
    let K := Fᗮ ⊓ P
    F ⊓ Pᗮ = ⊥ ∧ LinearMap.ker D = K ∧ finrank ℂ K = 4 ∧
    (∀ x ∈ Kᗮ, ε/(64*n) * ‖x‖ ≤ ‖D x‖) ∧
    finrank ℂ (lost A K) = 2 ∧
    (∀ x ∈ (lost A K)ᗮ ⊓ A, ‖x‖^2 ≤ (1 + (6*t)^2) * ‖pr K x‖^2) := by
  have hm : pr F = M := LinearMap.ext proj
  have np : 0 ≤ n := by linarith
  rw [band_binding P F M D proj action] at signal ⊢
  refine magnetic_chain hn ht he he1 small plus minus six index ?_ ?_ ?_ ?_ signal
  · simpa only [hm] using highA
  · simpa only [pr_other F, hm] using highB
  · intro b hb
    rw [pr_other, hm]
    exact (mul_le_mul_of_nonneg_left (lowB b hb) np).trans
      (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right price (norm_nonneg _))
  · intro p hp
    rw [hm]
    exact (mul_le_mul_of_nonneg_left (lowA p hp) np).trans
      (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right price (norm_nonneg _))

/-- Two stencils, one F. The reference test needs only the plus upper
count. Its stacked comparison and sample residual are paid per column.
The opposite test uses the stencil at the perturbed configuration. -/
theorem clutched_stencils (T₀ T : E →ₗ[ℂ] E) {e d κ L r : ℝ} (v : Fin 4 → E)
    (hn : 0 < n) (hk : 0 < κ) (hk1 : κ ≤ n) (hL : 0 ≤ L) (hr : 0 ≤ r)
    (diff₀ : ∀ x, ‖overlap P F x - T₀ x‖ ≤ e * ‖x‖)
    (diff : ∀ x, ‖overlap P F x - T x‖ ≤ d * ‖x‖)
    (opp : ∀ x ∈ Pᗮ, (κ/n+d) * ‖x‖ ≤ ‖T x‖)
    (upper : ∀ W : Submodule ℂ E, W ≤ P →
      (∀ x ∈ W, ‖T₀ x‖ ≤ e * ‖x‖) → finrank ℂ W ≤ 4)
    (gram : ∀ i j, ‖(if i = j then (1:ℂ) else 0) - ⟪v i,v j⟫_ℂ‖ ≤ r)
    (sample : ∀ i, ‖T₀ (v i)‖ + e * ‖v i‖ ≤ L/n^2)
    (small : 4 * (r + (L/(κ*n))^2) < 1) :
    let K := Fᗮ ⊓ P
    let u := fun i => pr K (v i)
    F ⊓ Pᗮ = ⊥ ∧ LinearMap.ker (overlap P F) = K ∧
    finrank ℂ K = 4 ∧ span ℂ (Set.range u) = K ∧
    (∀ i, ‖v i - u i‖ ≤ L/(κ*n)) ∧
    (∀ i j, ‖(if i = j then (1:ℂ) else 0) - ⟪u i,u j⟫_ℂ‖ ≤ r + (L/(κ*n))^2) := by
  have h := stencil_opposite diff opp
  have z := full_minus (div_pos hk hn) h
  have k := overlap_kernel P F
  rw [z, sup_bot_eq] at k
  have count : finrank ℂ (LinearMap.ker (overlap P F)) ≤ 4 := by
    apply upper _ (k.le.trans inf_le_right)
    intro x hx
    have g := diff₀ x
    rwa [LinearMap.mem_ker.mp hx, zero_sub, norm_neg] at g
  exact ⟨z, k, clutched_scale hn hk hk1 hL hr h count gram (stencil_residual diff₀ sample) small⟩

end XuGap.Sprint26
end

#print axioms XuGap.Sprint26.band_binding
#print axioms XuGap.Sprint26.band_count_input
#print axioms XuGap.Sprint26.clutched_stencils
