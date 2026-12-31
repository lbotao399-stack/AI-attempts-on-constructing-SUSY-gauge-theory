import TargetReconstruction.FluxInputs.BumpCurrent
import TargetReconstruction.FluxInputs.BumpGeometry

namespace TargetReconstruction.Flux
open Complex MeasureTheory Filter Paper
open scoped Topology ContDiff
noncomputable section

namespace Bump

variable {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V} {G : Points V}
    {J : Fin 4 → V} {k : ℕ} {x : Fin k → Space} {u : Fin k → V} {i : Fin k}
    {r : ℝ} {f g : Space → ℝ}

/-- On the faces the excised multiplier is one, so the surface integral is the given flux. -/
theorem surface (hr : 0 < r) (h : ∀ y ∈ cube 4 r, r ≤ dist (point (x i) y) (x i) →
      g (point (x i) y) = 1) :
    (∑ μ : Fin 4, ∫ z in cube 3 r,
      ((g • field G J x u μ) (point (x i) (μ.insertNth r z)) -
       (g • field G J x u μ) (point (x i) (μ.insertNth (-r) z)))) =
      boxFlux G J (x i) r x u := by
  unfold boxFlux
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Icc fun z hz => ?_
  have he (a : ℝ) (ha : |a| = r) :
      g (point (x i) (μ.insertNth a z)) = 1 := by
    obtain ⟨hm, hd⟩ := face (x i) μ hz ha
    exact h _ hm hd
  have hmul (p : Space) : (g • field G J x u μ) p = g p • field G J x u μ p := rfl
  simp only [hmul, he r (abs_of_pos hr), he (-r) (by rw [abs_neg, abs_of_pos hr]),
    one_smul, mul_sub]
  rfl

/-- Every sufficiently small box has flux equal to the negative integral of the density. -/
theorem flux_eq (E : Euclidean o G) (hc : Conserved G J) (hx : Function.Injective x)
    (hf : ContDiff ℝ ∞ f) (hs : HasCompactSupport f)
    (h₁ : ∀ᶠ p in 𝓝 (x i), f p = 1)
    (h₀ : ∀ j, j ≠ i → ∀ᶠ p in 𝓝 (x j), f p = 0) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), boxFlux G J (x i) s x u =
      -∑ μ, weight μ * ∫ p, (fderiv ℝ f p (EuclideanSpace.single μ 1) : ℂ) *
        corr G J x u μ p := by
  have hu (μ : Fin 4) (p : Space) (hp : p ∉ Set.range x) :
      ContDiffAt ℝ ∞ (field G J x u μ) p :=
    contDiffAt_const.mul (smooth_corr E hx hp μ)
  have hz (j : Fin k) : ∃ a : ℝ, ∀ᶠ p in 𝓝 (x j), f p = a := by
    by_cases hj : j = i
    · subst j
      exact ⟨1, h₁⟩
    exact ⟨0, h₀ j hj⟩
  have hi : Integrable (density f (field G J x u)) :=
    integrable_finsetSum _ fun μ _ => integrable_term hf hs hz hu μ
  filter_upwards [self_mem_nhdsWithin, small_cube h₁] with s hs' hbox
  have hr : 0 < s := hs'
  obtain ⟨g, hg, hgs, hgz, he, he'⟩ := excise hr hf hs h₀
  rw [← integral_density hf hs hz hu]
  symm
  refine (exterior (F := fun μ => g • field G J x u μ)
    (fun μ => smooth_mul (hu μ) hg hgz) (fun _ => hgs.smul_right)
    (x i) hr hi ?_ ?_).trans (surface hr ?_)
  · intro y hy
    simp [density, (zero_near (hbox y hy)).eq_of_nhds]
  · intro y hy
    rw [div_mul hg hgz hu (fun _ hp => conserved_div E hc hx hp)]
    simp only [density, (he' y hy).fderiv_eq]
  · intro y hy hd
    exact (he _ hd).trans (hbox y hy).self_of_nhds

end Bump

/-- The small-box flux limit gives the current identity for every admissible smooth cutoff. -/
theorem bumpNode : BumpNode := by
  intro V _ _ o G E J D hc hlim k u x hx i f hf hs h₁ h₀
  exact tendsto_nhds_unique tendsto_const_nhds
    ((hlim k u x hx i).congr' (Bump.flux_eq E hc hx hf hs h₁ h₀))

end
end TargetReconstruction.Flux
