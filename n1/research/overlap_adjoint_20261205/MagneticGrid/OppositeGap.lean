import AbsorbShift

/-!
# Recover the whole perturbed minus band from the two readings
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1350000
set_option maxRecDepth 4000

open Matrix Submodule Module
open XuGap.ActualFiniteSU2OverlapU01 (Op Config Site)
variable {n : ℕ} [NeZero n] {F M : Op n} {ε B δ : ℝ} {k : ℕ}

variable {t a η : ℝ}

omit [NeZero n] in
theorem plus_shift
    (diff : ∀ v, ‖onFields M v - onFields F v‖ ≤ a*‖v‖)
    (lp : ∀ p ∈ trialPlus n, ‖onFields M p‖ ≤ η*‖p‖)
    (price : (n:ℝ)*(a+η) ≤ t)
    (p : Fields n) (hp : p ∈ trialPlus n) :
    (n:ℝ)*‖onFields F p‖ ≤ t*‖p‖ := by
  have h := norm_sub_le_norm_sub_add_norm_sub (onFields F p) (onFields M p) 0
  rw [sub_zero,sub_zero,norm_sub_rev] at h
  have b := h.trans (add_le_add (diff p) (lp p hp))
  rw [←add_mul] at b
  exact (mul_le_mul_of_nonneg_left b (Nat.cast_nonneg n)).trans
    (by rw [←mul_assoc]; exact mul_le_mul_of_nonneg_right price (norm_nonneg _))

omit [NeZero n] in
theorem remaining_test (hf : Fᴴ=F)
    (low : ∀ p ∈ trialPlus n, (n:ℝ)*‖onFields F p‖ ≤ t*‖p‖)
    (w v : Fields n) (hw : w ∈ (physicalPlus n)ᗮ) :
    mixedTest F v ((n:ℝ)*‖w - onFields F w‖+t*‖w-v‖) := by
  intro p hp
  have h := split_norm ⟪p,bandDirac F v⟫_ℂ ⟪p,bandDirac F w⟫_ℂ
  rw [←inner_sub_right,←map_sub,opposite_entry F hf _ (v-w) (trial_plus n hp)] at h
  have b := h.trans (add_le_add (norm_inner_le_norm _ _) (norm_inner_le_norm _ _))
  rw [band_minus _ _ hw,norm_sub_rev v] at b
  linarith only [mul_le_mul_of_nonneg_left b (Nat.cast_nonneg (α:=ℝ) n),
    mul_le_mul_of_nonneg_right (low p hp) (norm_nonneg (w-v))]

omit [NeZero n] in
theorem shift_remainder
    (diff : ∀ v, ‖onFields M v - onFields F v‖ ≤ a*‖v‖)
    (lm : ∀ v ∈ trialMinus n, ‖v - onFields M v‖ ≤ η*‖v‖)
    (price : (n:ℝ)*(a+η) ≤ t) (hη : 0 ≤ η)
    (hm : ∀ u ∈ (trialMinus n)ᗮ ⊓ (physicalPlus n)ᗮ, ‖u‖ ≤ 6*(n:ℝ)*‖u - onFields M u‖)
    (w : Fields n) (hw : w ∈ (physicalPlus n)ᗮ) :
    ‖w - ((trialMinus n).orthogonalProjection w : Fields n)‖ ≤
      6*((n:ℝ)*‖w - onFields F w‖+t*‖w‖) := by
  let v := ((trialMinus n).orthogonalProjection w : Fields n)
  have hv : v ∈ trialMinus n := ((trialMinus n).orthogonalProjection w).property
  have b := hm (w-v) ⟨sub_orthogonalProjection_mem_orthogonal _,
    (physicalPlus n)ᗮ.sub_mem hw (trial_minus n hv)⟩
  have d : w-v - onFields M (w-v) =
      (w-onFields F w) - (onFields M w - onFields F w) - (v-onFields M v) := by
    rw [map_sub]; abel
  rw [d] at b
  have u : ‖v - onFields M v‖ ≤ η*‖w‖ := (lm v hv).trans
    (mul_le_mul_of_nonneg_left (projection_contraction (trialMinus n) w) hη)
  have q := (norm_sub_le ((w-onFields F w) - (onFields M w - onFields F w)) (v-onFields M v)).trans (add_le_add ((norm_sub_le (w-onFields F w) _).trans
    (add_le_add le_rfl (diff w))) u)
  change ‖w-v‖ ≤ _
  refine (b.trans (mul_le_mul_of_nonneg_left q (by positivity))).trans ?_
  linarith only [mul_le_mul_of_nonneg_right price (norm_nonneg w)]

theorem shifted_lower (hf : Fᴴ=F)
    (diff : ∀ v, ‖onFields M v - onFields F v‖ ≤ a*‖v‖)
    (lp : ∀ v ∈ trialPlus n, ‖onFields M v‖ ≤ η*‖v‖)
    (lm : ∀ v ∈ trialMinus n, ‖v - onFields M v‖ ≤ η*‖v‖)
    (price : (n:ℝ)*(a+η) ≤ t) (hη : 0 ≤ η) (s : smallShift ε t)
    (hm : ∀ u ∈ (trialMinus n)ᗮ ⊓ (physicalPlus n)ᗮ, ‖u‖ ≤ 6*(n:ℝ)*‖u - onFields M u‖)
    (res : responseBound F ε)
    (w : Fields n) (hw : w ∈ (physicalPlus n)ᗮ) :
    ε/(96*(n:ℝ))*‖w‖ ≤ ‖w - onFields F w‖ := by
  let v := ((trialMinus n).orthogonalProjection w : Fields n)
  have hv : v ∈ trialMinus n := ((trialMinus n).orthogonalProjection w).property
  have m := res v hv _ (remaining_test hf (plus_shift diff lp price) w v hw)
  have b := shift_remainder diff lm price hη hm w hw
  have r := norm_sub_le_norm_sub_add_norm_sub w v 0
  rw [sub_zero,sub_zero,add_comm] at r
  have q := absorb_shift s (norm_nonneg w) (by positivity) r b m
  rw [←div_div,div_mul_eq_mul_div,div_le_iff₀ (by exact_mod_cast NeZero.pos n : (0:ℝ) < n)]
  linarith only [q]

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.plus_shift
#print axioms XuGap.MagneticGrid.remaining_test
#print axioms XuGap.MagneticGrid.shift_remainder
#print axioms XuGap.MagneticGrid.shifted_lower
