import TargetLabelMotion.Slot

/-! Fixed disjoint slots see no additional collision once the period is large.
The admissible margin is chosen before testing a lattice translate. -/

namespace TargetLabelMotion
open Matrix Complex TargetReconstruction Paper
open scoped ComplexConjugate
noncomputable section
open Filter
open scoped Topology SchwartzMap

variable {p : ℕ → ℝ} {N : ℕ → ℕ → ℕ+} {Z : ℕ → ℕ → Matrix Field Field ℂ}
  {X : RawArray p N Z} {c : SU2 → ℝ} {β : ℕ → ℕ → ℝ}

private theorem periodic_shift (n : Fin 4 → ℤ) (hn : n ≠ 0) :
    1 ≤ ‖(WithLp.toLp 2 fun μ => (n μ : ℝ) : Space)‖ := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hn
  apply le_trans _ (PiLp.norm_apply_le (WithLp.toLp 2 fun μ => (n μ : ℝ) : Space) i)
  change 1 ≤ ‖(n i : ℝ)‖
  rw [Real.norm_eq_abs]
  change n i ≠ 0 at hi
  exact_mod_cast Int.one_le_abs hi

theorem eventual_separation {R : Type} {w : Word R} {d : ℕ → ℝ}
    (hd : Tendsto d atTop atTop) (h : Disjoined w) :
    ∀ᶠ m in atTop, Separate (d m) w := by
  have ev : ∀ᶠ m in atTop, ∀ᶠ ε : ℝ in 𝓝[>] 0, w.Pairwise fun e e' =>
      ∀ x ∈ tsupport e.2, ∀ y ∈ tsupport e'.2, ∀ n : Fin 4 → ℤ,
        ε ≤ ‖x - y - d m • (WithLp.toLp 2 fun μ => (n μ : ℝ) : Space)‖ := by
    simp only [List.pairwise_iff_get, eventually_all]
    intro i j hij
    have a := (h.1 _ (w.get_mem i)).isCompact
    have b := (h.1 _ (w.get_mem j)).isCompact
    obtain ⟨r,hr,hs⟩ := (List.pairwise_iff_get.mp h.2 i j hij).exists_thickenings a b.isClosed
    obtain ⟨A,hA⟩ := a.isBounded.exists_norm_le
    obtain ⟨B,hB⟩ := b.isBounded.exists_norm_le
    filter_upwards [hd.eventually (eventually_ge_atTop (A+B+r)),
      hd.eventually (eventually_ge_atTop 0)] with m hm hm'
    filter_upwards [Ioo_mem_nhdsGT hr] with ε he x hx y hy n
    by_cases hn : n = 0
    · subst n
      have hxy : r ≤ ‖x - y‖ := by
        rw [← dist_eq_norm]
        exact le_of_not_gt fun l => Set.disjoint_left.mp hs
          (Metric.self_subset_thickening hr _ hx) (Metric.mem_thickening_iff.mpr ⟨y,hy,l⟩)
      have h0 : (WithLp.toLp 2 fun _ => (0 : ℝ) : Space) = 0 := rfl
      simpa [h0] using he.2.le.trans hxy
    · rw [norm_sub_rev]
      apply le_trans _ (norm_sub_norm_le _ _)
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hm']
      have hl := mul_le_mul_of_nonneg_left (periodic_shift n hn) hm'
      have hu := (norm_sub_le x y).trans (add_le_add (hA x hx) (hB y hy))
      linarith [he.2]
  filter_upwards [ev] with m em
  obtain ⟨ε,hε,hw⟩ := (eventually_mem_nhdsWithin.and em).exists
  exact ⟨ε,hε,h.1,hw⟩

end
end TargetLabelMotion

#print axioms TargetLabelMotion.eventual_separation
