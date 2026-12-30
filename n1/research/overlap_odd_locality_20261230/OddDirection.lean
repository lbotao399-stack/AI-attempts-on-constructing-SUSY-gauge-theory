import OddCone

/-!
# Separating any spacelike difference with an open cone
-/
noncomputable section
open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace
open Complex Matrix
open GoT GoT.Theory LocalStress
namespace OddLocal
variable {T : Theory}

open Set

def Direction (u : E4) : Prop := u 0 = 0 ∧ 0 < ‖spatial u‖

theorem flip_dir {u : E4} (h : Direction u) : Direction (-u) := by
  exact ⟨by simp [h.1], by rw [show spatial (-u) = -spatial u from rfl, norm_neg]; exact h.2⟩

theorem some_cone {x y : E4} (h : (x 0 - y 0)^2 < spaceSq (x-y)) :
    ∃ u : E4, Direction u ∧ Cone u (x-y) := by
  let z := x-y
  let u : E4 := z - EuclideanSpace.single 0 (z 0)
  have he : spatial u = spatial z := by
    ext i
    change z i.succ - (EuclideanSpace.single (0 : Fin 4) (z 0)) i.succ = z i.succ
    simp [EuclideanSpace.single_apply]
  have hc : |z 0| < ‖spatial z‖ := by
    rw [spatial_norm, Real.lt_sqrt (abs_nonneg _), sq_abs]
    exact h
  have hp := (abs_nonneg _).trans_lt hc
  refine ⟨u, ⟨by simp [u], by rwa [he]⟩, ?_⟩
  change ‖spatial u‖ * |z 0| < ⟪spatial u, spatial z⟫_ℝ
  rw [he, real_inner_self_eq_norm_sq, sq]
  exact mul_lt_mul_of_pos_left hc hp

theorem wide {u z : E4} (h : Direction u) :
    ∀ᶠ t : ℝ in Filter.atTop, Cone u (t • u + z) := by
  have e : 0 < ⟪spatial u, spatial u⟫_ℝ := by
    rw [real_inner_self_eq_norm_sq]
    exact sq_pos_of_pos h.2
  filter_upwards [Filter.eventually_gt_atTop
    ((‖spatial u‖ * |z 0| - ⟪spatial u, spatial z⟫_ℝ) / ⟪spatial u, spatial u⟫_ℝ)] with t ht
  unfold Cone
  rw [PiLp.add_apply, PiLp.smul_apply, h.1, smul_zero, zero_add,
    spatial_add, spatial_smul, inner_add_right, real_inner_smul_right]
  exact (sub_lt_iff_lt_add).mp ((div_lt_iff₀ e).mp ht)

#print axioms OddLocal.Direction
#print axioms OddLocal.flip_dir
#print axioms OddLocal.some_cone
#print axioms OddLocal.wide
end OddLocal
