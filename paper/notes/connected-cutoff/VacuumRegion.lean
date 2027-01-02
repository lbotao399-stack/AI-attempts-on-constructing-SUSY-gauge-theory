import VacuumTile

/-! # Locality of a vacuum form tested against one bounded cell -/
namespace Paper
open Filter
open scoped Topology SchwartzMap
noncomputable section
set_option maxHeartbeats 1200000
local notation "Test" => 𝓢(Space,ℂ)
variable {B : Test →ₗ[ℝ] Test →ₗ[ℝ] ℝ}

private theorem cell_causal_bound {x y : Space} (h : 0 ≤ lorentzForm (x-y) (x-y))
    (j : Fin 3) : |x j.castSucc - y j.castSucc| ≤ |x 3 - y 3| := by
  change 0 ≤ lorentzForm (fun i => x i - y i) (fun i => x i - y i) at h
  simp [lorentzForm,metric,Fin.sum_univ_four] at h
  apply sq_le_sq.mp
  fin_cases j
  · change (x 0 - y 0)^2 ≤ (x 3 - y 3)^2
    linarith only [h,sq_nonneg (x 1-y 1),sq_nonneg (x 2-y 2)]
  · change (x 1 - y 1)^2 ≤ (x 3 - y 3)^2
    linarith only [h,sq_nonneg (x 0-y 0),sq_nonneg (x 2-y 2)]
  · change (x 2 - y 2)^2 ≤ (x 3 - y 3)^2
    linarith only [h,sq_nonneg (x 0-y 0),sq_nonneg (x 1-y 1)]

namespace VacuumForm

theorem cell_probe (hB : VacuumForm B) {M N : ℕ} {f g q : Test}
    (hf : tileReal f) (hg : tileReal g) (hq : tileReal q)
    (hs : ∀ x ∈ tsupport f, |x 3| ≤ M ∧ ∀ j : Fin 3, |x j.castSucc| ≤ 2)
    (he : ∀ y : Space, (N:ℝ) < |y 3| ∨ (∀ j : Fin 3, |y j.castSucc| < M+(N:ℝ)+3) →
      g y = q y) : B f g = B f q := by
  apply sub_eq_zero.mp
  rw [← map_sub]
  apply hB.local_ _ _ hf
  · intro y
    change g y - q y = star (g y - q y)
    rw [star_sub,← hg y,← hq y]
  intro x hx y hy
  by_contra! h
  apply (show y ∉ tsupport (g-q:Test) from ?_) hy
  apply notMem_tsupport_iff_eventuallyEq.mpr
  have hc (i : Fin 4) : Continuous (fun u : Space => |u i|) := by fun_prop
  have ho : ∀ᶠ u : Space in 𝓝 y,
      (N:ℝ) < |u 3| ∨ ∀ j : Fin 3, |u j.castSucc| < M+(N:ℝ)+3 := by
    by_cases hN : (N:ℝ) < |y 3|
    · exact ((hc 3).continuousAt.eventually (lt_mem_nhds hN)).mono fun _ h' => Or.inl h'
    suffices H : ∀ᶠ u : Space in 𝓝 y, ∀ j : Fin 3, |u j.castSucc| < M+(N:ℝ)+3 from
      H.mono fun _ h' => Or.inr h'
    refine eventually_all.mpr fun j => (hc j.castSucc).continuousAt.eventually (gt_mem_nhds ?_)
    have h1 := (abs_sub (x 3) (y 3)).trans (add_le_add (hs x hx).1 (le_of_not_gt hN))
    have h2 := (cell_causal_bound h j).trans h1
    have h3 := abs_sub (x j.castSucc) (x j.castSucc-y j.castSucc)
    rw [sub_sub_cancel] at h3
    linarith only [h3,h2,(hs x hx).2 j]
  filter_upwards [ho] with u hu
  exact sub_eq_zero.mpr (he u hu)

end VacuumForm
end
end Paper
