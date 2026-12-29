import MovingRows
import MovingStage

/-! Actual common source maps, with exact preservation of every earlier
product and a fallback that still factors through the normalized output. -/

noncomputable section
open Finset XuGap.Sprint07 XuGap.Sprint07.Actual
open XuGap.ActualFiniteSU2OverlapU01
open scoped InnerProductSpace Matrix
namespace XuGap.MovingObserver
set_option maxHeartbeats 1600000

open XuGap.PositiveHistory XuGap.OriginalMeasure
open XuGap.ActualD01SpectralProjection XuGap.ActualD01NativeInverse
open XuGap.ActualU1PolaritySpectralU01 XuGap.ActualU2GWAlgebra
variable {n : ℕ} [NeZero n] (U : Config n)

open LinearMap
variable {k : ℕ} (B : Fine n →ₗ[ℂ] Fine k)

omit [NeZero n] in
theorem earlier {l : ℕ} (C : Fine k →ₗ[ℂ] Fine l) (y : Fine l) :
    invisible B (adjoint (C.comp B) y) = 0 := by
  rw [adjoint_comp,comp_apply]
  let x := adjoint B (adjoint C y)
  have he := invis_inner B x (invisible B x) (invis_zero B x)
  have hz : ⟪invisible B x,x⟫_ℂ = 0 := by
    change ⟪invisible B x,adjoint B (adjoint C y)⟫_ℂ = 0
    rw [adjoint_inner_right,invis_zero,inner_zero_left]
  exact inner_self_eq_zero.mp (he.trans hz)

def Readable (mass A : ℝ) (F : Fine n →ₗ[ℂ] Fine n) : Prop :=
  (∀ x, invisible B x = 0 → F x = x) ∧
  (∀ x, ∃ y : Fine k, adjoint (normalized B) y = F x ∧ ‖y‖ = ‖F x‖) ∧
  ∀ v : Slot n → ℂ,
    rowSize (row (F (column v))) ≤ 5*rowSize v ∧
    rowSize ((v-row (F (column v))) ᵥ* (massive U mass)⁻¹) ≤ A * rowSize v

variable (β m : ℝ) (ha : gaugeDensity β U ≠ 0) (hm : 0 < m) (hm' : m < 1)
include ha hm hm'

theorem fallback : ∃ F, Readable U B m (1/m) F := by
  let F := LinearMap.id - invisible B
  have he (x : Fine n) : F x = x - invisible B x := rfl
  have hp (x : Fine n) : invisible B (F x) = 0 := by
    rw [he,map_sub,invis_fix B _ (invis_zero B x),sub_self]
  refine ⟨F,fun x h => by rw [he,h,sub_zero],fun x => normalized_lift B _ (hp x),fun v => ?_⟩
  have ht : ‖invisible B (column v)‖ ≤ rowSize v := by
    rw [← column_norm v]
    apply le_of_sq_le_sq _ (norm_nonneg _)
    linarith only [split_norm B (column v),sq_nonneg ‖normalized B (column v)‖]
  constructor
  · rw [row_norm,he]
    exact (norm_sub_le _ _).trans (by linarith [column_norm v,size_nonneg v])
  · have hv : v-row (F (column v)) = row (invisible B (column v)) := by
      have h (x y : Fine n) : row (x-y) = row x-row y := by
        change star (⇑x-⇑y) = _
        rw [star_sub]; rfl
      rw [he,h,row_column,sub_sub_cancel]
    refine (inverse_cap β m U ha hm hm'.le _).trans ?_
    rw [hv,row_norm,one_div,inv_mul_eq_div]
    exact div_le_div_of_nonneg_right ht hm.le

theorem readable_low {h : ℝ} (hh : 0 < h)
    (hproj : ∀ x, B x = 0 → ‖low U (h^2) x‖^2 ≤ 1/2 * ‖x‖^2) :
    ∃ F, Readable U B m (2/h) F := by
  obtain ⟨L,hL⟩ := common_reading B (action U h)
    (fun x hx => smooth_coercive U h hh x (hproj x hx)) (smooth_contraction U h hh)
  let F := LinearMap.id - (action U h).comp L
  have hv (x : Fine n) : F x = x - action U h (L x) := rfl
  have hb (x) := (hL x).2.1
  refine ⟨F,fun x he => (hL x).2.2.1 he,fun x => ?_,fun v => ?_⟩
  · obtain ⟨y,hy,hn,_⟩ := (hL x).2.2.2
    exact ⟨y,hy,hn⟩
  · constructor
    · rw [row_norm,← column_norm v,hv]
      obtain ⟨y,_,hn,hy⟩ := (hL (column v)).2.2.2
      exact hn.ge.trans hy
    · rw [div_mul_eq_mul_div]
      exact (omitted_price U β m ha hm hm' hh L hb v).1

variable {Λ : Type*} [Fintype Λ]
  (p : Site k → Site n × Λ → ℝ)
  (T : Site k → Site n × Λ → Fibre →ₗᵢ[ℂ] Fibre)

theorem moving_readable {h b W ε M r : ℝ} {Z : Site n → ℝ}
    (hh : 0 < h) (hb : 0 < b) (he : 0 < ε) (he' : ε ≤ 1/2)
    (hmh : m^2 ≤ h^2) (hsmall : h^2 ≤ 1/2) (hr : 0 ≤ r) (hn : ∀ t, 0 ≤ Z t)
    (d : Data p T U b (h^2) ε M r Z)
    (hZ : 4 * h^2 * r * ∑ i, marked U m Z i ≤ M) :
    ∃ F, Readable U (measured p T b W) m (2/h) F := by
  have hz := (tilt_trace U β m (h^2) r ha hm hmh hsmall hr d.H Z hn d.strong).trans hZ
  have hv := actual_deficit p T U b (h^2) ε M r Z d hz
  have hs : 0 < wave b W := div_pos (Real.exp_pos _) (Real.sqrt_pos.mpr hb)
  apply readable_low U _ β m ha hm hm' hh
  intro x h0
  exact (invisible_projection U (measured p T b W) hs he
    (column_bound p T b _ d.path_nonneg d.rows d.columns)
    (fun v hx => low_retained p T b _ d.columns v (hv v hx)) x h0).trans
    (mul_le_mul_of_nonneg_right he' (sq_nonneg _))

#print axioms XuGap.MovingObserver.earlier
#print axioms XuGap.MovingObserver.fallback
#print axioms XuGap.MovingObserver.readable_low
#print axioms XuGap.MovingObserver.moving_readable

end XuGap.MovingObserver
