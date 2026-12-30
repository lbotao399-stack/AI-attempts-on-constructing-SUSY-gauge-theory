import Recon.Proof.SmoothTools

/-! # Node `Extend` of `Stmt/Smooth.lean`: multiply each test by a cutoff -/

noncomputable section
open scoped ContDiff SchwartzMap Topology
open Function Metric GoT LatticeGap LatticeDag SchwartzKernel

namespace Recon.Smooth

/-- Multiplication by a test function. -/
theorem exists_mul (χ : Test) : ∃ L : Test →L[ℂ] Test, ∀ (f : Test) x, L f x = f x * χ x := by
  have h : (fun x => χ x : E4 → ℂ).HasTemperateGrowth := by
    refine ⟨χ.smooth', fun n => ⟨0, sn n χ, fun x => ?_⟩⟩
    simpa using norm_iteratedFDeriv_le_sn le_rfl χ x
  exact ⟨SchwartzMap.bilinLeftCLM (ContinuousLinearMap.mul ℂ ℂ) h, fun f x => rfl⟩

theorem exists_mul_bound (χ : Test) (m : ℕ) : ∃ (L : Test →ₗ[ℂ] Test) (C : ℝ) (m' : ℕ), 0 ≤ C ∧ (∀ (f : Test) x, L f x = f x * χ x) ∧ ∀ f : Test, sn m (L f) ≤ C * sn m' f := by
  obtain ⟨L, hL⟩ := exists_mul χ
  obtain ⟨C, m', hC, h⟩ := exists_sn ((sn m).comp L.toLinearMap) ((continuous_sn m).comp L.continuous)
  exact ⟨L.toLinearMap, C, m', hC, hL, h⟩

theorem extend : Extend := by
  intro k T y r C m hr hb hadd hsmul
  obtain ⟨χ, -, c2, c3⟩ := exists_window y (half_pos hr) (half_lt_self hr)
  choose L A n hA hL hn using fun j => exists_mul_bound (χ j) m
  have supp : ∀ f : Fin k → Test, In y r fun j => L j (f j) := fun f j => by
    refine (closure_mono fun x hx => ?_).trans (c2 j)
    rw [mem_support, hL] at hx
    exact right_ne_zero_of_mul hx
  have up : ∀ (f : Fin k → Test) a x, (fun j => L j (update f a x j)) = update (fun j => L j (f j)) a (L a x) := fun f a x => by
    funext j
    by_cases e : j = a
    · subst e; simp
    · simp [update_of_ne e]
  let W : Multil k :=
    { toFun := fun f => T fun j => L j (f j)
      map_update_add' := by
        intro d f a x x'
        obtain rfl := Subsingleton.elim d (instDecidableEqFin k)
        have h := supp (update f a x); have h' := supp (update f a x')
        rw [up] at h h'
        rw [up, up, up, map_add]
        exact hadd _ a _ _ h h'
      map_update_smul' := by
        intro d f a c x
        obtain rfl := Subsingleton.elim d (instDecidableEqFin k)
        have h := supp (update f a x)
        rw [up] at h
        rw [up, up, map_smul]
        exact hsmul _ a c _ h }
  refine ⟨W, Finset.univ.sup n, ⟨|C| * ∏ j, A j, fun f => ?_⟩, fun f hf => ?_⟩
  · refine (hb _ (supp f)).trans ?_
    rw [mul_assoc, ← Finset.prod_mul_distrib]
    refine mul_le_mul (le_abs_self C) (Finset.prod_le_prod (fun _ _ => sn_nonneg _ _) fun j _ => (hn j (f j)).trans ?_)
      (Finset.prod_nonneg fun _ _ => sn_nonneg _ _) (abs_nonneg C)
    exact mul_le_mul_of_nonneg_left (sn_mono (Finset.le_sup (Finset.mem_univ j)) _) (hA j)
  · change T (fun j => L j (f j)) = T f
    congr 1; funext j; ext x
    rw [hL]
    by_cases hx : f j x = 0
    · simp [hx]
    · rw [c3 j x (hf j (subset_tsupport _ hx)), mul_one]

example : Extend := extend

end Recon.Smooth
