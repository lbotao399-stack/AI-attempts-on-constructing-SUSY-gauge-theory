import XuGap.CapGrid
import XuGap.VacuumLocality

/-!
# Local odd fields and adjoints in a continuous rotation orbit
-/

noncomputable section

open MeasureTheory Real Filter Topology

open scoped SchwartzMap FourierTransform ContDiff ENat InnerProductSpace

namespace XuGap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

variable {T : SpatialSpectrum H} {R : ℝ} {v w : H}

/-- Pairwise graded locality on the vacuum. The second term has reversed field order. -/
def CrossLocal (T : SpatialSpectrum H) (R : ℝ) (v w v' w' : H) : Prop :=
  ∀ x y, R < ‖y-x‖ →
    ⟪T.U x v,T.U y v'⟫_ℂ + ⟪T.U y w',T.U x w⟫_ℂ = 0

structure VacuumOrbit (T : SpatialSpectrum H) (R : ℝ) (v w : H) where
  V : ℝ → ℝ → H ≃ₗᵢ[ℂ] H
  unit : ∀ z, V 0 0 z = z
  strong : ∀ z, ContinuousAt (fun a : ℝ × ℝ => V a.1 a.2 z) (0,0)
  cov : ∀ u b, u^2 + b^2 ≤ 1 → ∀ S, MeasurableSet S →
    (T.μ (V u b v)).real S = (T.μ v).real (turnSet u b S)
  far : ∀ u b, u^2 + b^2 ≤ 1 → ∀ u' b', u'^2 + b'^2 ≤ 1 →
    CrossLocal T R (V u b v) (V u b w) (V u' b' v) (V u' b' w)

theorem VacuumOrbit.locality (A : VacuumOrbit T R v w) : VacuumLocal T R v w := by
  have h := A.far 0 0 (by norm_num) 0 0 (by norm_num)
  simp only [A.unit] at h
  exact h

theorem VacuumOrbit.diff (A : VacuumOrbit T R v w) {u b : ℝ} (h : u^2 + b^2 ≤ 1) :
    VacuumLocal T R (v-A.V u b v) (w-A.V u b w) := by
  intro x y hxy
  have h₁ := A.locality x y hxy
  have h₂ := A.far 0 0 (by norm_num) u b h x y hxy
  have h₃ := A.far u b h 0 0 (by norm_num) x y hxy
  have h₄ := A.far u b h u b h x y hxy
  simp only [A.unit] at h₂ h₃
  simp only [map_sub,inner_sub_left,inner_sub_right]
  linear_combination h₁ - h₂ - h₃ + h₄

theorem VacuumOrbit.small_cost (A : VacuumOrbit T R v w) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1/2 ∧ ∀ u b, |u| < δ → |b| < δ →
    vacuumCost R (v-A.V u b v) (w-A.V u b w) ≤ ε := by
  let f := fun a : ℝ × ℝ => (v-A.V a.1 a.2 v,w-A.V a.1 a.2 w)
  have hc : ContinuousAt f (0,0) :=
    (continuousAt_const.sub (A.strong v)).prodMk_nhds (continuousAt_const.sub (A.strong w))
  have ht : Tendsto (fun a => vacuumCost R (f a).1 (f a).2) (𝓝 (0,0)) (𝓝 0) := by
    have hs := (vacuumCost_cont (H := H) R).continuousAt.comp hc
    unfold ContinuousAt at hs
    simpa only [Function.comp_def,f,A.unit,sub_self,vacuumCost_zero] using hs
  obtain ⟨δ,hδ,h⟩ := Metric.eventually_nhds_iff.mp (ht.eventually (gt_mem_nhds hε))
  refine ⟨min δ (1/2),lt_min hδ (by norm_num),min_le_right _ _,?_⟩
  intro u b hu hb
  apply le_of_lt
  apply h (y := (u,b))
  rw [dist_eq_norm,show ((0,0):ℝ × ℝ) = 0 from rfl,sub_zero,Prod.norm_def]
  exact max_lt (by simpa [Real.norm_eq_abs] using (lt_min_iff.mp hu).1)
    (by simpa [Real.norm_eq_abs] using (lt_min_iff.mp hb).1)

theorem SpatialSpectrum.split_vector (T : SpatialSpectrum H) {S : Set (ℝ × Spatial)}
    (hS : MeasurableSet S) (v z : H) :
    (T.μ v).real S ≤ 2 * (T.μ z).real S + 2 * (T.μ (v-z)).real S := by
  simp only [T.mass _ hS,map_sub]
  have h : ‖T.P S v‖ ≤ ‖T.P S z‖ + ‖T.P S v - T.P S z‖ := by
    simpa only [add_sub_cancel] using norm_add_le (T.P S z) (T.P S v - T.P S z)
  refine (pow_le_pow_left₀ (norm_nonneg _) h 2).trans ?_
  nlinarith [sq_nonneg (‖T.P S z‖ - ‖T.P S v - T.P S z‖)]

end XuGap
