import OddDirection
import BalanceMixed

/-!
# Large translations put compact supports in one cone
-/
noncomputable section
open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace
open Complex Matrix
open GoT GoT.Theory LocalStress
namespace OddLocal
variable {T : Theory}

open Set Filter Topology

def Beyond (u : E4) (A : Set E4) : Prop := ∀ x : E4, ∀ᶠ t : ℝ in atTop, t • u + x ∈ A

theorem far_all {u : E4} (d : Direction u) (K : Set E4) (c : IsCompact K) :
    Beyond u {z | ∀ x ∈ K, Cone u (z + x)} := by
  intro y
  let b (v : E4) := ‖spatial u‖ * |(y+v) 0| - ⟪spatial u, spatial (y+v)⟫_ℝ
  have cb : Continuous b := by
    have a : Continuous (fun v : E4 => y + v) := continuous_const.add continuous_id
    exact (continuous_const.mul ((coord 0).comp a).abs).sub
      (continuous_const.inner (continuous_spatial.comp a))
  obtain ⟨B,hB⟩ := (c.image cb).bddAbove
  have e : 0 < ⟪spatial u, spatial u⟫_ℝ := by
    rw [real_inner_self_eq_norm_sq]
    exact sq_pos_of_pos d.2
  filter_upwards [eventually_gt_atTop (B / ⟪spatial u, spatial u⟫_ℝ)] with t ht
  intro x hx
  have h := lt_of_le_of_lt (hB (mem_image_of_mem b hx)) ((div_lt_iff₀ e).mp ht)
  unfold Cone
  rw [add_assoc, PiLp.add_apply, PiLp.smul_apply, d.1, smul_zero, zero_add,
    spatial_add, spatial_smul, inner_add_right, real_inner_smul_right]
  exact sub_lt_iff_lt_add.mp h

theorem far_support {u : E4} (d : Direction u) (f g : Test)
    (c : HasCompactSupport f) (k : HasCompactSupport g) :
    Beyond u {z | ∀ x ∈ tsupport f, ∀ y ∈ tsupport g, Cone u (z + (x-y))} := by
  let b (x : E4 × E4) := x.1 - x.2
  have p := (IsCompact.prod c k).image (show Continuous b by unfold b; fun_prop)
  intro v
  filter_upwards [far_all d _ p v] with t ht
  exact fun x hx y hy => ht _ ⟨(x,y),⟨hx,hy⟩,rfl⟩

#print axioms OddLocal.Beyond
#print axioms OddLocal.far_all
#print axioms OddLocal.far_support
end OddLocal
