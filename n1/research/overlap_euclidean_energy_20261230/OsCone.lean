import OsClaim

/-!
# Closure of the cone and comparison along arbitrarily late cutoffs
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate NNReal
open GoT
namespace OsReflection
variable {ι : Type} [Fintype ι] {A : ℕ → ι → ι → ℂ} {M : ι → ι → ℂ}

theorem closed (t : ∀ i j, Tendsto (fun n => A n i j) atTop (𝓝 (M i j)))
    (p : ∀ n, PSD (A n)) : PSD M := by
  intro c
  have v : Tendsto (fun n => quadratic (A n) c) atTop (𝓝 (quadratic M c)) := by
    apply tendsto_finset_sum
    intro i _
    apply tendsto_finset_sum
    intro j _
    exact tendsto_const_nhds.mul (tendsto_const_nhds.mul (t i j))
  refine ⟨?_,?_⟩
  · have e : Tendsto (fun n => (quadratic (A n) c).im) atTop (𝓝 0) := by
      simp only [(fun n => (p n c).1)]
      exact tendsto_const_nhds
    exact tendsto_nhds_unique (Complex.continuous_im.continuousAt.tendsto.comp v) e
  · exact ge_of_tendsto (Complex.continuous_re.continuousAt.tendsto.comp v)
      (Eventually.of_forall (fun n => (p n c).2))

theorem compare (t : ∀ i j, Tendsto (fun n => A n i j) atTop (𝓝 (M i j)))
    (p : ∀ ε : ℝ, 0 < ε → ∃ᶠ n in atTop,
      ∃ B : ι → ι → ℂ, PSD B ∧ ∀ i j, ‖A n i j - B i j‖ ≤ ε) : PSD M := by
  obtain ⟨k,m,d⟩ := extraction_forall_of_frequently
    (fun n : ℕ => p ((1/2)^n) (by positivity))
  choose B b e using d
  refine closed (A := B) ?_ b
  intro i j
  have s : Tendsto (fun n => A (k n) i j - B n i j) atTop (𝓝 0) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    simp only [sub_zero]
    exact squeeze_zero (fun _ => norm_nonneg _) (fun n => e n i j)
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
  have v := ((t i j).comp m.tendsto_atTop).sub s
  simpa only [Function.comp_apply,sub_sub_cancel,sub_zero] using v

#print axioms OsReflection.closed
#print axioms OsReflection.compare
end OsReflection
