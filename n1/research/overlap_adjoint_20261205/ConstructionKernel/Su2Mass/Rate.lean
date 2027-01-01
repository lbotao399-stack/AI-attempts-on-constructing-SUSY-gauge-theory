import Su2Mass.Variation
import Su2Mass.Scale

/-! Cutoff-explicit comparison with zero mass. The bounds apply before taking any limit in spacing or size. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
namespace XuGap.Su2Construction
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open OriginalMeasure OriginalMeasure.Occupied WardGram
attribute [local instance] slot_nonzero
set_option maxHeartbeats 480000
set_option maxRecDepth 4400

variable {k d n : ℕ} {r : FixedRegulator} {m t u : ℝ}

theorem price_temporary (r : FixedRegulator) :
    massPrice r * |temporaryMass r - 0| ≤ 1 / (r.geometry.n:ℝ)^r.geometry.n := by
  rw [sub_zero,abs_of_pos (temporary_bounds r).1]
  apply le_trans _ (temporary_bounds r).2.2.2
  rw [mul_assoc]
  exact le_mul_of_one_le_left (mul_nonneg (price_nonnegative r) (temporary_interval r).1)
    (one_le_pow₀ (by norm_num))

theorem polynomial_rate (r : FixedRegulator) {K : ℝ} {q : ℕ}
    (hK : 0 ≤ K) (hq : q+1 ≤ r.geometry.n) {x : ℝ}
    (hx : x ≤ K * (r.geometry.n:ℝ)^q) :
    massPrice r * |temporaryMass r - 0| * x ≤ K / (r.geometry.n:ℝ) := by
  have hn := zero_lt_one.trans_le (mesh_one r)
  have h := mul_le_mul_of_nonneg_left hx (mul_nonneg (price_nonnegative r) (abs_nonneg (temporaryMass r - 0)))
  refine h.trans ((mul_le_mul_of_nonneg_right (price_temporary r) (by positivity)).trans ?_)
  apply le_trans (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_left zero_le_one (by positivity)
    (pow_le_pow_right₀ (mesh_one r) hq)) (by positivity))
  rw [pow_succ]
  exact le_of_eq (by field_simp; rw [mul_assoc])

theorem inverse_mesh (R : ℕ → FixedRegulator)
    (hn : Tendsto (fun j => (R j).geometry.n) atTop atTop) :
    Tendsto (fun j => 1 / ((R j).geometry.n:ℝ)^(R j).geometry.n) atTop (𝓝 0) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    ((tendsto_natCast_atTop_atTop.comp hn).const_div_atTop (1:ℝ))
  · intro j; dsimp; positivity
  intro j
  have h := mesh_one (R j)
  exact div_le_div_of_nonneg_left zero_le_one (zero_lt_one.trans_le h)
    (le_self_pow₀ h (NeZero.ne _))

theorem stage_limit (R : ℕ → FixedRegulator)
    (hn : Tendsto (fun j => (R j).geometry.n) atTop atTop) :
    Tendsto (fun j => temporaryMass (R j)) atTop (𝓝[>] 0) ∧
    Tendsto (fun j => temporaryMass (R j) / (R j).spacing) atTop (𝓝[>] 0) := by
  have hp := fun j => (temporary_bounds (R j)).1
  have ht := fun j => div_pos (hp j) (R j).spacing_pos
  exact ⟨tendsto_nhdsWithin_iff.mpr
    ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (inverse_mesh R hn)
      (fun j => (hp j).le) (fun j => (temporary_bounds (R j)).2.1), .of_forall hp⟩,
    tendsto_nhdsWithin_iff.mpr
    ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (inverse_mesh R hn)
      (fun j => (ht j).le) (fun j => (temporary_bounds (R j)).2.2.1), .of_forall ht⟩⟩

end XuGap.Su2Construction
end
