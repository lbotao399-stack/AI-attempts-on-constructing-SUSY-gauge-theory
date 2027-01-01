import XuGap.TransferKernel

/-!
# Finite translation averages in a vacuum sector

Minimize the norm in the closed real convex hull of a translation
orbit. The minimizer is fixed, so it vanishes for a centered vector.
No rate of clustering or assumption on the continuous spectrum is used.
-/

noncomputable section

open MeasureTheory Real Filter Topology

open scoped SchwartzMap FourierTransform ContDiff ENat InnerProductSpace

namespace XuGap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

structure VacuumTranslations (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] where
  U : Momentum → H →L[ℂ] H
  vac : H
  mul : ∀ x y v, U x (U y v) = U (x+y) v
  isometry : ∀ x v, ‖U x v‖ = ‖v‖
  invariant : ∀ x v, ⟪vac,U x v⟫_ℂ = ⟪vac,v⟫_ℂ
  unique : ∀ v, ⟪vac,v⟫_ℂ = 0 → (∀ x, U x v = v) → v = 0

variable (T : VacuumTranslations H)

def VacuumTranslations.hull (v : H) :=
  convexHull ℝ (Set.range fun x => T.U x v)

theorem VacuumTranslations.hull_shift (v : H) (x : Momentum) :
    Set.MapsTo (T.U x) (closure (T.hull v)) (closure (T.hull v)) := by
  apply Set.MapsTo.closure _ (T.U x).continuous
  change T.hull v ⊆ T.U x ⁻¹' T.hull v
  refine convexHull_min ?_
    ((convex_convexHull ℝ _).linear_preimage ((T.U x).toLinearMap.restrictScalars ℝ))
  rintro _ ⟨y,rfl⟩
  exact subset_convexHull ℝ _ ⟨x+y,(T.mul x y v).symm⟩

theorem VacuumTranslations.hull_center {v : H} (h : ⟪T.vac,v⟫_ℂ = 0) :
    closure (T.hull v) ⊆ {w | ⟪T.vac,w⟫_ℂ = 0} := by
  apply closure_minimal _ (isClosed_eq (continuous_const.inner continuous_id) continuous_const)
  have hz : Convex ℝ {z : ℂ | z = 0} := convex_singleton 0
  refine convexHull_min ?_ (hz.linear_preimage ((innerSL ℂ T.vac).toLinearMap.restrictScalars ℝ))
  rintro _ ⟨x,rfl⟩
  exact (T.invariant x v).trans h

variable [CompleteSpace H]

theorem VacuumTranslations.zero_mem {v : H} (h : ⟪T.vac,v⟫_ℂ = 0) :
    (0:H) ∈ closure (T.hull v) := by
  letI : InnerProductSpace ℝ H := InnerProductSpace.rclikeToReal ℂ H
  have hc : Convex ℝ (closure (T.hull v)) := (convex_convexHull ℝ _).closure
  have hn : (closure (T.hull v)).Nonempty :=
    ⟨T.U 0 v,subset_closure (subset_convexHull ℝ _ ⟨0,rfl⟩)⟩
  obtain ⟨u,hu,hm⟩ := exists_norm_eq_iInf_of_complete_convex hn isClosed_closure.isComplete hc 0
  have e : u = 0 := by
    apply T.unique _ (T.hull_center h hu)
    intro x
    have b := (norm_eq_iInf_iff_real_inner_le_zero hc hu).mp hm _ (T.hull_shift v x hu)
    rw [zero_sub,inner_neg_left,inner_sub_right,real_inner_self_eq_norm_sq] at b
    have hd : ‖u - T.U x u‖^2 ≤ 0 := by
      rw [norm_sub_sq_real,T.isometry]
      linarith
    exact (sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (u-T.U x u)]))).symm
  rwa [e] at hu

theorem VacuumTranslations.far_constant {v w : H} (h : ⟪T.vac,v⟫_ℂ = 0)
    (ray : ℕ → Momentum) {z : ℂ} {M : ℝ}
    (hb : ∀ x, ∀ᶠ n : ℕ in atTop, ‖⟪w,T.U (ray n+x) v⟫_ℂ-z‖ ≤ M) : ‖z‖ ≤ M := by
  let S := {u : H | ∀ᶠ n : ℕ in atTop, ‖⟪w,T.U (ray n) u⟫_ℂ-z‖ ≤ M}
  have hc : Convex ℝ S := by
    intro u hu t ht a b ha hb' he
    filter_upwards [hu,ht] with n hn hn'
    let F := (innerSL ℂ w).comp (T.U (ray n))
    have cv := (convex_closedBall z M).linear_preimage (F.toLinearMap.restrictScalars ℝ)
    have e : F (a • u + b • t) ∈ Metric.closedBall z M :=
      cv (show F u ∈ Metric.closedBall z M by rwa [Metric.mem_closedBall,dist_eq_norm])
        (show F t ∈ Metric.closedBall z M by rwa [Metric.mem_closedBall,dist_eq_norm]) ha hb' he
    rwa [Metric.mem_closedBall,dist_eq_norm] at e
  have hs : T.hull v ⊆ S := by
    refine convexHull_min ?_ hc
    rintro _ ⟨x,rfl⟩
    filter_upwards [hb x] with n hn
    rwa [T.mul]
  have ha : closure (T.hull v) ⊆ {u : H | ‖z‖ ≤ M + ‖w‖ * ‖u‖} := by
    apply closure_minimal _ (isClosed_le continuous_const (by fun_prop))
    intro u hu
    obtain ⟨n,hn⟩ := (hs hu).exists
    have hm := norm_inner_le_norm w (T.U (ray n) u) (𝕜 := ℂ)
    rw [T.isometry] at hm
    rw [norm_sub_rev] at hn
    exact (sub_le_iff_le_add.mp ((norm_sub_norm_le z _).trans hn)).trans (add_le_add le_rfl hm)
  have hz : ‖z‖ ≤ M + ‖w‖ * ‖(0:H)‖ := ha (T.zero_mem h)
  simpa using hz

end XuGap
