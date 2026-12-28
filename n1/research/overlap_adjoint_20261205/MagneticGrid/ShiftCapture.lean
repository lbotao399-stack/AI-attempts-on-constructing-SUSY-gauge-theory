import TrialCapture
import OppositeGap

/-!
# From the perturbed kernel to the sampled plus projection
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1350000
set_option maxRecDepth 4000

open Submodule Module
open XuGap.ActualFiniteSU2OverlapU01 (Op Config Site advance)
variable {n : ℕ} [NeZero n]

variable {M F : Op n} {a η t : ℝ}

omit [NeZero n] in
theorem plus_remainder
    (diff : ∀ v, ‖onFields M v - onFields F v‖ ≤ a*‖v‖)
    (lp : ∀ v ∈ trialPlus n, ‖onFields M v‖ ≤ η*‖v‖)
    (price : (n:ℝ)*(a+η) ≤ t) (hη : 0 ≤ η) (ht : t ≤ 1/1024)
    (hp : ∀ u ∈ (trialPlus n)ᗮ ⊓ physicalPlus n, ‖u‖ ≤ 6*(n:ℝ)*‖onFields M u‖)
    (w : Fields n) (hw : w ∈ physicalPlus n) (hz : onFields F w = 0) :
    ‖w - ((trialPlus n).orthogonalProjection w : Fields n)‖ ≤ 1/128*‖w‖ := by
  let v := ((trialPlus n).orthogonalProjection w : Fields n)
  have hv : v ∈ trialPlus n := ((trialPlus n).orthogonalProjection w).property
  have b := hp (w-v) ⟨sub_orthogonalProjection_mem_orthogonal _,
    (physicalPlus n).sub_mem hw (trial_plus n hv)⟩
  have d := diff w
  rw [hz,sub_zero] at d
  have u := (lp v hv).trans
    (mul_le_mul_of_nonneg_left (projection_contraction (trialPlus n) w) hη)
  rw [map_sub] at b
  have q := (norm_sub_le _ _).trans (add_le_add d u)
  refine (b.trans (mul_le_mul_of_nonneg_left q (by positivity))).trans ?_
  linarith only [mul_le_mul_of_nonneg_right (price.trans ht) (norm_nonneg w),norm_nonneg w]

def captures (F : Op n) (K : ℕ) : Prop :=
  ∀ u ∈ missing F, ∀ r : ℝ, ‖u‖^2/8 ≤ weight (gridProbe n r K) (asSite u)

theorem controlled_profiles :
    ∃ (N : ℕ) (C : ℝ), 0 < C ∧ ∀ (n : ℕ) [NeZero n], N ≤ n →
    ∀ (k K : ℕ), n=4*k*K → 12*C ≤ K →
    ∀ F : Op n, (∀ u ∈ missing F, ‖u - ((trialPlus n).orthogonalProjection u : Fields n)‖ ≤
      1/128*‖u‖) → captures F K := by
  obtain ⟨N,C,hc,h⟩ := trial_bonds
  refine ⟨N,C,hc,?_⟩
  intro n _ ge k K side scale F near u hu r
  exact weight_stable u _ r (near _ hu)
    (trial_weight_bound _ hc (h n ge _ ((trialPlus n).orthogonalProjection u).property) side scale r)

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.plus_remainder
#print axioms XuGap.MagneticGrid.controlled_profiles
