import LatticeCentre.Approx

/-! Upgrade the one-point bound at each fixed period. Its possibly very
large auxiliary constant changes only the mesh of the finite net. -/

noncomputable section

open scoped ContDiff BigOperators
open Filter Topology Set GoT LatticeGap LatticeDag LatticeDag.BoundsSplit

namespace LatticeCentre

theorem scale_bound {f : Test} {K : Set E4} {r : ℕ} {C b : ℝ} {F : Test →ₗ[ℂ] ℂ}
    (B : ∀ g : Test, tsupport g ⊆ K → small r g 1 → ‖F g‖ ≤ C)
    (s : tsupport f ⊆ K) (hb : 0 ≤ b) (h : small r f b) : ‖F f‖ ≤ b * C := by
  rcases hb.eq_or_lt with z | z
  · subst b
    have e : f = 0 := by
      apply SchwartzMap.ext
      intro x
      exact norm_le_zero_iff.mp ((SchwartzMap.norm_le_seminorm ℂ f x).trans (h 0 (Nat.zero_le _)))
    simp [e]
  have hs : tsupport ((b : ℂ)⁻¹ • f : Test) ⊆ K := by
    refine (closure_mono (t := Function.support f) ?_).trans s
    intro x hx w
    apply hx
    change (b : ℂ)⁻¹ • f x = 0
    rw [w, smul_zero]
  have a : small r ((b : ℂ)⁻¹ • f) 1 := by
    intro j hj
    rw [map_smul_eq_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos z]
    exact (inv_mul_le_iff₀ z).mpr (by simpa using h j hj)
  have q := B _ hs a
  rw [map_smul, norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos z] at q
  exact (inv_mul_le_iff₀ z).mp q

theorem uniform_bound {K : Set E4} (hK : IsCompact K) {r : ℕ} {C D : ℝ}
    (F : ℕ → Test →ₗ[ℂ] ℂ)
    (point : ∀ f : Test, tsupport f ⊆ K → small r f 1 → ∀ᶠ N in atTop, ‖F N f‖ ≤ C)
    (hd : 0 ≤ D)
    (fixed : ∀ᶠ N in atTop, ∀ f : Test, tsupport f ⊆ K → small r f 1 → ‖F N f‖ ≤ D) :
    ∀ᶠ N in atTop, ∀ f : Test, tsupport f ⊆ K → small (r + 1) f 1 → ‖F N f‖ ≤ C + 1 := by
  have pos : 0 < D + 1 := by positivity
  obtain ⟨B, fB, good, approx⟩ := net K hK r (inv_pos.mpr pos)
  have simultaneous : ∀ᶠ N in atTop, ∀ g ∈ B, ‖F N g‖ ≤ C := by
    rw [← fB.coe_toFinset]
    exact (Filter.eventually_all_finset _).mpr fun g hg =>
      let a := good g (fB.mem_toFinset.mp hg)
      point g a.1 (fun j hj => a.2 j (Nat.le.step hj))
  filter_upwards [fixed, simultaneous] with N u h f s b
  obtain ⟨g, hg, he⟩ := approx f s b
  have w := scale_bound u (sub_support s (good _ hg).1) (inv_nonneg.mpr pos.le) he
  rw [map_sub] at w
  calc ‖F N f‖ ≤ ‖F N g‖ + ‖F N f - F N g‖ := by
        simpa [add_comm] using norm_add_le (F N f - F N g) (F N g)
       _ ≤ C + 1 := add_le_add (h _ hg) (w.trans ((inv_mul_le_iff₀ pos).mpr (by linarith)))

end LatticeCentre

#print axioms LatticeCentre.scale_bound
#print axioms LatticeCentre.uniform_bound
