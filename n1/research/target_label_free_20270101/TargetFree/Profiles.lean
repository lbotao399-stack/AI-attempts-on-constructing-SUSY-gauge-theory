import TargetReconstruction.Statements.PointsFromWords

/-! Normalized, arbitrarily localized test functions of the actual target. -/

namespace TargetFree
open Matrix
noncomputable section
open Paper TargetReconstruction MeasureTheory Filter
open scoped ContDiff Topology SchwartzMap

theorem profile_exists (a : Space) {r : ℝ} (hr : 0 < r) :
    ∃ f : Test, ProfileAt r a f := by
  let b : ContDiffBump a := ⟨r/2, r, by positivity, by linarith⟩
  let g : Space → ℂ := Complex.ofRealCLM ∘ b.normed volume
  have hg : HasCompactSupport g := (b.hasCompactSupport_normed (μ := volume)).comp_left
    (g := Complex.ofRealCLM) (map_zero _)
  have hd : ContDiff ℝ ∞ g := Complex.ofRealCLM.contDiff.comp b.contDiff_normed
  refine ⟨hg.toSchwartzMap hd, ?_, ?_, ?_⟩
  · change tsupport g ⊆ _
    exact (tsupport_comp_subset (g := Complex.ofRealCLM) (map_zero _) (b.normed volume)).trans
      (b.tsupport_normed_eq (μ := volume)).subset
  · intro x
    exact ⟨_, b.nonneg_normed (μ := volume) x, rfl⟩
  · change (∫ x, (b.normed volume x : ℂ)) = 1
    rw [integral_complex_ofReal,b.integral_normed,Complex.ofReal_one]

variable {r : ℝ} {x y : Space} {f g : Test}

theorem compact_of_profile (hf : ProfileAt r x f) : HasCompactSupport f :=
  (isCompact_closedBall x r).of_isClosed_subset (isClosed_tsupport _) hf.1

theorem profile_norm (hf : ProfileAt r x f) : ∫ z, ‖f z‖ = 1 := by
  have h : ∀ z, (‖f z‖ : ℂ) = f z := by
    intro z
    obtain ⟨t,ht,he⟩ := hf.2.1 z
    rw [he,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ht]
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal,Complex.ofReal_one]
  simp only [h,hf.2.2]

theorem product_radius (hf : ProfileAt r x f) (hg : ProfileAt r y g)
    {z : Space × Space} (a : z.1 ∈ tsupport f) (b : z.2 ∈ tsupport g) :
    dist z (x,y) ≤ r := by
  rw [Prod.dist_eq]
  exact max_le (hf.1 a) (hg.1 b)

theorem profile_room (hxy : y 3 < x 3) :
    ∃ d > 0, ∀ r : ℝ, r ≤ d → ∀ f g : Test, ProfileAt r x f → ProfileAt r y g → Separated f g := by
  have u : ∀ᶠ z : Space × Space in 𝓝 (x,y), z.2 3 < z.1 3 :=
    (isOpen_lt (by fun_prop : Continuous fun z : Space × Space => z.2 3)
      (by fun_prop : Continuous fun z : Space × Space => z.1 3)).mem_nhds hxy
  obtain ⟨d,hd,he⟩ := Metric.nhds_basis_closedBall.eventually_iff.mp u
  refine ⟨d,hd,fun s hs _ _ hf hg => ⟨compact_of_profile hf,compact_of_profile hg,?_⟩⟩
  intro a ha b hb
  exact @he (a,b) ((product_radius hf hg (z := (a,b)) ha hb).trans hs)

end
end TargetFree

#print axioms TargetFree.profile_exists
#print axioms TargetFree.compact_of_profile
#print axioms TargetFree.profile_norm
#print axioms TargetFree.product_radius
#print axioms TargetFree.profile_room
