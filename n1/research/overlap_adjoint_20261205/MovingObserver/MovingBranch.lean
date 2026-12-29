import MovingBorel

/-! The two branches with their closed-relation witnesses. Only the
admitted branch uses an inverse of the fermion operator. -/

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

theorem project_branch (β m : ℝ) (ha : gaugeDensity β U ≠ 0) (hm : 0 < m) (hm' : m < 1) :
    Readable U B m (1/m) (LinearMap.id-invisible B) := by
  let F := LinearMap.id - invisible B
  have he (x : Fine n) : F x = x - invisible B x := rfl
  have hp (x : Fine n) : invisible B (F x) = 0 := by
    rw [he,map_sub,invis_fix B _ (invis_zero B x),sub_self]
  change Readable U B m (1/m) F
  refine ⟨fun x h => by rw [he,h,sub_zero],fun x => normalized_lift B _ (hp x),fun v => ?_⟩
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

theorem solve_branch (β m : ℝ) (ha : gaugeDensity β U ≠ 0) (hm : 0 < m) (hm' : m < 1)
    {h : ℝ} (hh : 0 < h)
    (hproj : ∀ x, B x = 0 → ‖low U (h^2) x‖^2 ≤ 1/2 * ‖x‖^2) :
    ∃ F, Readable U B m (2/h) F ∧ ∀ x, ∃ z w,
      Relation h (((dirac U).toContinuousLinearMap,B.toContinuousLinearMap),x) (F x,z,w) := by
  obtain ⟨L,hL⟩ := bounded_solution B (action U h)
    (fun x hx => smooth_coercive U h hh x (hproj x hx))
  let F := LinearMap.id - (action U h).comp L
  have hv (x : Fine n) : F x = x - action U h (L x) := rfl
  have hb (x) := (hL x).2.2.1
  refine ⟨F,⟨?_,?_,?_⟩,fun x => solve_graph U B h hh L x (hL x).1 (hL x).2.1⟩
  · intro x he
    rw [hv,(hL x).2.2.2 he,map_zero,sub_zero]
  · exact fun x => normalized_lift B (F x) (by rw [hv,map_sub,(hL x).2.1,sub_self])
  · intro v
    constructor
    · rw [row_norm,← column_norm v,hv]
      exact (norm_sub_le _ _).trans (by
        linarith only [smooth_contraction U h hh (L (column v)),hb (column v)])
    · rw [div_mul_eq_mul_div]
      exact (omitted_price U β m ha hm hm' hh L hb v).1

theorem measurable_selection {Ω : Type*} [MeasurableSpace Ω]
    (g : Ω → Config n) (hg : Measurable g)
    (C : Ω → Fine n →ₗ[ℂ] Fine k)
    (hc : Measurable fun ω => (C ω).toContinuousLinearMap)
    (β m : ℝ) (hm : 0 < m) (hm' : m < 1) {h : ℝ} (hh : 0 < h)
    (E : Set Ω) (hE : MeasurableSet E)
    (hproj : ∀ ω ∉ E, gaugeDensity β (g ω) ≠ 0 →
      ∀ x, C ω x = 0 → ‖low (g ω) (h^2) x‖^2 ≤ 1/2 * ‖x‖^2) :
    ∃ F : Ω → Fine n →ₗ[ℂ] Fine n,
      (∀ f : Ω → Slot n → ℂ, Measurable f → Measurable (fun ω => row (F ω (column (f ω))))) ∧
      ∀ ω, gaugeDensity β (g ω) ≠ 0 →
        Readable (g ω) (C ω) m (by classical exact if ω ∈ E then 1/m else 2/h) (F ω) := by
  classical
  let G := Eᶜ ∩ {ω | gaugeDensity β (g ω) ≠ 0}
  have hG : MeasurableSet G := hE.compl.inter
    ((XuGap.ActualU1GaugeContinuityU01.gaugeDensity_continuous β).measurable.comp hg
      (isClosed_singleton (x := (0:ℝ))).isOpen_compl.measurableSet)
  let D := G.piecewise (fun ω => extended (g ω)) (fun _ => ContinuousLinearMap.id ℂ (Fine n))
  have hD : Measurable D := (extended_continuous.measurable.comp hg).piecewise hG measurable_const
  have hs (ω) : ∃ F : Fine n →ₗ[ℂ] Fine n,
      (∀ x, ∃ z w, Relation h ((D ω,(C ω).toContinuousLinearMap),x) (F x,z,w)) ∧
      (gaugeDensity β (g ω) ≠ 0 →
        Readable (g ω) (C ω) m (if ω ∈ E then 1/m else 2/h) F) := by
    by_cases hw : ω ∈ G
    · obtain ⟨F,hf,ht⟩ := solve_branch (g ω) (C ω) β m hw.2 hm hm' hh
        (hproj ω hw.1 hw.2)
      have ho : ω ∉ E := hw.1
      rw [if_neg ho]
      refine ⟨F,?_,fun _ => hf⟩
      unfold D
      rw [Set.piecewise_eq_of_mem _ _ _ hw,extended_admitted β _ hw.2]
      exact ht
    · refine ⟨LinearMap.id-invisible (C ω),?_,fun ha => ?_⟩
      · unfold D
        rw [Set.piecewise_eq_of_not_mem _ _ _ hw]
        exact fallback_graph (C ω) h
      · have ho : ω ∈ E := by by_contra he; exact hw ⟨he,ha⟩
        rw [if_pos ho]
        exact project_branch _ _ β m ha hm hm'
  choose F hF using hs
  exact ⟨F,column_history hh D hD _ hc F (fun ω => (hF ω).1),fun ω => (hF ω).2⟩

#print axioms XuGap.MovingObserver.project_branch
#print axioms XuGap.MovingObserver.solve_branch
#print axioms XuGap.MovingObserver.measurable_selection

end XuGap.MovingObserver
