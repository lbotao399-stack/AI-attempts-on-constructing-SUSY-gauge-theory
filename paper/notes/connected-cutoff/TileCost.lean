import VacuumTile

/-! # Uniform estimates on the translated errors from continuity alone -/
set_option autoImplicit false
namespace Paper
open Filter
open scoped Topology SchwartzMap ContDiff
noncomputable section

local notation "Test" => 𝓢(Space,ℂ)
variable {P : Test} {h : ℕ → Test} {b : (Fin 3 → ℝ) → ℝ}
  {L M : ℕ} {e : ℕ → Tile → Test} {B : Test →ₗ[ℝ] Test →ₗ[ℝ] ℝ}

private theorem tile_continuous_bound (hx : TileExpansion P h b L M e)
    (F : Test → ℝ) (hF : Continuous F) (h0 : F 0 = 0)
    (d : ℕ) (hd : ∀ (c : ℝ) (x : Test), F (c • x) = c^d * F x) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℕ, ∀ i ∈ tileBox (L*(R+1)), |F (((R:ℝ)+1) • e R i)| ≤ C := by
  by_contra! hn
  choose R i hi hlarge using fun n : ℕ => hn (((n:ℝ)+1)^d) (by positivity)
  let X := fun n : ℕ => (((R n:ℝ)+1) • e (R n) (i n))
  have ht : Tendsto (fun n : ℕ => ((n:ℝ)+1)⁻¹ • X n) atTop (𝓝 0) := by
    apply ((schwartz_withSeminorms ℂ Space ℂ).tendsto_nhds _ _).mpr
    rintro ⟨k,m⟩ ε hε
    obtain ⟨C,hC⟩ := hx.bound k m
    have hl : Tendsto (fun n : ℕ => C / ((n:ℝ)+1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_atTop_mono
        (fun n : ℕ => le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 1))
        tendsto_natCast_atTop_atTop)
    filter_upwards [hl.eventually (gt_mem_nhds hε)] with n hn
    dsimp only [X]
    rw [sub_zero, smul_smul, ← algebraMap_smul ℂ, map_smul_eq_mul,
      RCLike.algebraMap_eq_ofReal, RCLike.norm_ofReal, abs_of_nonneg (by positivity)]
    apply lt_of_le_of_lt _ hn
    change _ ≤ C / ((n:ℝ)+1)
    rw [mul_assoc,div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left (hC _ _ (hi n)) (by positivity)
  have hz := ((hF.tendsto _).comp ht).abs
  rw [h0,abs_zero] at hz
  obtain ⟨n,hn⟩ := (hz.eventually (gt_mem_nhds zero_lt_one)).exists
  change |F (((n:ℝ)+1)⁻¹ • X n)| < 1 at hn
  rw [hd,abs_mul,abs_of_nonneg (by positivity : 0 ≤ ((n:ℝ)+1)⁻¹ ^ d), inv_pow,
    inv_mul_lt_iff₀ (by positivity),mul_one] at hn
  exact (hlarge n).not_ge hn.le

namespace TileExpansion

theorem bound_fixed (hx : TileExpansion P h b L M e) (hB : VacuumForm B)
    (f : Test) : ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℕ, ∀ i ∈ tileBox (L*(R+1)),
    |B (((R:ℝ)+1) • e R i) f| ≤ C := by
  exact tile_continuous_bound hx (fun g => B g f)
    (hB.cont.comp (continuous_id.prodMk continuous_const)) (by simp) 1
    (by intros; simp)

end TileExpansion

namespace TileExpansion

theorem bound_diag (hx : TileExpansion P h b L M e) (hB : VacuumForm B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℕ, ∀ i ∈ tileBox (L*(R+1)),
    |B (((R:ℝ)+1) • e R i) (((R:ℝ)+1) • e R i)| ≤ C := by
  exact tile_continuous_bound hx (fun g => B g g)
    (hB.cont.comp (continuous_id.prodMk continuous_id)) (by simp) 2
    (by intros; simp [sq, mul_assoc])

end TileExpansion

end
end Paper
