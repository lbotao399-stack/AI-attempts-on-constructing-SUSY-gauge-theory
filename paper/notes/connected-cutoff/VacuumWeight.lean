import TileBox
import TileCost

/-! # Lower bound on plateau volume and upper bound on cell errors -/
namespace Paper
open Filter
open scoped Topology SchwartzMap
noncomputable section
set_option maxHeartbeats 1000000
local notation "Test" => 𝓢(Space,ℂ)

theorem charge_weight_count {L : ℕ} (hL : 1 ≤ L) (R : ℕ) :
    ((R:ℝ)+1)^3 ≤ ∑ i ∈ tileBox (L*(R+1)), tileWeight chargeSpatialBump R i := by
  have hr : 0 < (R:ℝ)+1 := by positivity
  have hs : tileBox (R+1) ⊆ tileBox (L*(R+1)) := by
    intro i hi
    rw [mem_tileBox_norm] at hi ⊢
    exact hi.trans (by exact_mod_cast Nat.le_mul_of_pos_left (R+1) hL)
  have he (i : Tile) (hi : i ∈ tileBox (R+1)) :
      tileWeight chargeSpatialBump R i = 1 := by
    apply chargeSpatialBump.one_of_mem_closedBall
    rw [Metric.mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos hr]
    change ((R:ℝ)+1)⁻¹ * ‖tilePoint i‖ ≤ 1
    rw [inv_mul_le_iff₀ hr,mul_one]
    simpa using mem_tileBox_norm.mp hi
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg hs
    (f:=tileWeight chargeSpatialBump R) (fun i _ _ => chargeSpatialBump.nonneg))
  rw [Finset.sum_congr rfl he,Finset.sum_const,nsmul_eq_mul,mul_one,tileBox_card]
  push_cast
  exact pow_le_pow_left₀ hr.le (by linarith [(Nat.cast_nonneg (α:=ℝ) R)]) 3

namespace TileExpansion

theorem fixed_error_sum {B : Test →ₗ[ℝ] Test →ₗ[ℝ] ℝ} {P : Test} {h : ℕ → Test}
    {b : (Fin 3 → ℝ) → ℝ} {L M : ℕ} {e : ℕ → Tile → Test}
    (hx : TileExpansion P h b L M e) (hB : VacuumForm B) (f : Test) :
    ∃ K : ℝ, ∀ R : ℕ, |((R:ℝ)+1) * ∑ i ∈ tileBox (L*(R+1)), B (e R i) f| ≤
      ((R:ℝ)+1)^3*K := by
  obtain ⟨C,hC,H⟩ := hx.bound_fixed hB f
  refine ⟨(2*(L:ℝ)+1)^3*C,fun R => ?_⟩
  let I := tileBox (L*(R+1))
  rw [Finset.mul_sum]
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
  have hc : ∀ i ∈ I, |((R:ℝ)+1) * B (e R i) f| ≤ C := by
    intro i hi
    simpa only [map_smul,LinearMap.smul_apply,smul_eq_mul] using H R i hi
  refine (Finset.sum_le_sum hc).trans ?_
  unfold I
  rw [Finset.sum_const,nsmul_eq_mul,tileBox_card,← mul_assoc (((R:ℝ)+1)^3) _ C,← mul_pow]
  apply mul_le_mul_of_nonneg_right _ hC
  push_cast
  exact pow_le_pow_left₀ (by positivity) (by nlinarith [Nat.cast_nonneg (α:=ℝ) R]) 3

end TileExpansion
end
end Paper
