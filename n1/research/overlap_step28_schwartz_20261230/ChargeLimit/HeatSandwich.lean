import ChargeLimit.HeatFlow

/-! Two-sided heat smoothing. In the spatial commutator both
the left and right factors are varied at positive heat. -/
noncomputable section
open Paper MeasureTheory Filter Set
open scoped Topology SchwartzMap
namespace ChargeLimit.Heat
open Ordered Tubes
open scoped InnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

namespace Flow
variable (K : Flow E) {t s : ℝ}

def sand (t : ℝ) (a : Three) (M : EndOp E) :=
  K.spatial t a * M * K.spatial t (-a)

lemma sand_zero (t : ℝ) (M : EndOp E) :
    K.sand t 0 M = K.act (tick t) * M * K.act (tick t) := by
  simp [sand,spatial]

lemma sand_continuous (t : ℝ) (a : Three) : Continuous (K.sand t a) :=
  (continuous_const.mul continuous_id).mul continuous_const

lemma sand_spatial (ht : 0 < t) (M : EndOp E) : Continuous fun a : Three => K.sand t a M :=
  ((K.spatial_continuous ht).mul continuous_const).mul
    ((K.spatial_continuous ht).comp continuous_neg)

lemma sandwich_bound {L R : EndOp E} (hL : ‖L‖ ≤ 1) (hR : ‖R‖ ≤ 1) (M : EndOp E) :
    ‖L * M * R‖ ≤ ‖M‖ := by
  refine (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) hR).trans ?_)
  exact (norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) hL)

lemma sand_norm (ht : 0 < t) (a : Three) (M : EndOp E) : ‖K.sand t a M‖ ≤ ‖M‖ :=
  sandwich_bound (K.spatial_norm ht a) (K.spatial_norm ht (-a)) M

lemma sand_diff (ht : 0 < t) (a : Three) (M U : EndOp E) :
    ‖K.sand t a M - K.sand t a U‖ ≤ ‖M - U‖ := by
  simpa only [sand,mul_sub,sub_mul] using K.sand_norm ht a (M-U)

lemma sand_join (ht : 0 < t) (hs : 0 < s) (a : Three) (M : EndOp E) :
    K.sand t a (K.sand s 0 M) = K.sand (t+s) a M := by
  have hL := K.join _ (spatial_future ht a) _ (tick_future hs)
  have hR := K.join _ (tick_future hs) _ (spatial_future ht (-a))
  rw [add_right_comm] at hL
  rw [← add_assoc,add_comm (tick s)] at hR
  rw [sand_zero,sand,sand,spatial,spatial,spatial,spatial,tick_add,hL,hR]
  simp only [mul_assoc]

theorem sand_move (ht : 0 < t) (a : Three) (M : EndOp E) :
    ‖K.sand (t/2) a M - K.sand (t/2) 0 M‖ ≤ 8*‖a‖/t * ‖M‖ := by
  let L := K.spatial (t/2) a
  let R := K.spatial (t/2) (-a)
  let U := K.act (tick (t/2))
  have hL : ‖L-U‖ ≤ 2 * ‖a‖ / (t/2) := K.displacement (half_pos ht) a
  have hR : ‖R-U‖ ≤ 2 * ‖a‖ / (t/2) := by
    simpa only [norm_neg] using K.displacement (half_pos ht) (-a)
  have hu : ‖U‖ ≤ 1 := K.contract _ (tick_future (half_pos ht))
  have hv : ‖R‖ ≤ 1 := K.spatial_norm (half_pos ht) _
  rw [sand_zero]
  change ‖L * M * R - U * M * U‖ ≤ _
  rw [show L*M*R - U*M*U = (L-U)*M*R + U*M*(R-U) by
    rw [sub_mul,sub_mul,mul_sub,sub_add_sub_cancel]]
  refine (norm_add_le _ _).trans ?_
  calc
    _ ≤ (‖L-U‖ * ‖M‖) * ‖R‖ + (‖U‖ * ‖M‖) * ‖R-U‖ :=
      add_le_add ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)))
        ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)))
    _ ≤ (2 * ‖a‖ / (t/2) * ‖M‖) * 1 + (1 * ‖M‖) * (2 * ‖a‖ / (t/2)) := by gcongr
    _ = _ := by ring

end Flow
end ChargeLimit.Heat
