import PatchGap.Lines

/-! Analytic inverse in a neighborhood with a smooth continuation. Only its identity neighborhood is used to solve stationarity. -/
namespace XuGap.PatchGap
noncomputable section
open scoped BigOperators

open Filter Topology
open scoped ContDiff
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

theorem invert_lines {f : E → E} (h : ContDiff ℝ ω f) (z : f 0 = 0)
    (d : ∀ v, HasDerivAt (fun t : ℝ => f (t • v)) v 0) :
    ∃ g : E → E, ContDiff ℝ ∞ g ∧ ContDiffAt ℝ ω g 0 ∧
      (∀ᶠ x in 𝓝 0, g (f x) = x) ∧
      HasFDerivAt g (ContinuousLinearEquiv.refl ℝ E : E →L[ℝ] E) 0 := by
  have a := h.contDiffAt (x := 0)
  have hn : (ω : WithTop ℕ∞) ≠ 0 := by simp
  have tan := id_lines h d
  let j := a.localInverse tan hn
  have an : ContDiffAt ℝ ω j 0 := by
    have q : ContDiffAt ℝ ω j (f 0) := a.to_localInverse tan hn
    rwa [z] at q
  obtain ⟨ρ, dr, same, cap⟩ := HeldChart.inside (an.eventually (by simp))
  let g := j ∘ ρ
  have agree : g =ᶠ[𝓝 0] j := same.mono fun _ e => congrArg j e
  have ag : ContDiffAt ℝ ω g 0 := an.congr_of_eventuallyEq agree
  have eq : g ∘ f =ᶠ[𝓝 0] id := by
    have b : Tendsto f (𝓝 0) (𝓝 0) := by simpa only [z] using h.continuous.tendsto 0
    have l : ∀ᶠ x in 𝓝 0, j (f x) = x := (a.hasStrictFDerivAt' tan hn).eventually_left_inverse
    filter_upwards [b.eventually agree,l] with x hx e
    exact hx.trans e
  refine ⟨g,contDiff_iff_contDiffAt.mpr fun x => ((cap x).of_le le_top).comp x dr.contDiffAt,
    ag,eq,?_⟩
  have diff := ag.differentiableAt (by simp)
  have de := eq.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp 0 (by rw [z]; exact diff) tan.differentiableAt,z,tan.fderiv,fderiv_id] at de
  have sameD : fderiv ℝ g 0 = (ContinuousLinearEquiv.refl ℝ E : E →L[ℝ] E) := by
    ext v : 1
    exact DFunLike.congr_fun de v
  rw [← sameD]
  exact diff.hasFDerivAt

end
end XuGap.PatchGap
#print axioms XuGap.PatchGap.invert_lines
