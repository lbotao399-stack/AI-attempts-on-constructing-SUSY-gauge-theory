import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
Actual changing-window accounting. Q is chosen before seeing the history.
The probes can overlap. All integrals use one measure and one denominator,
which may be absorbed in the measure. There is no conditioning on repairs.
-/
noncomputable section
open MeasureTheory
namespace XuGap.Sprint28

variable {H P F L : Type*}

/-- An unchanged-link guarantee on a deterministic repair window implies
a genuine failed test, with the current (possibly smaller) threshold. -/
theorem repaired_flag {U : Type*} (Q : Finset P) (chord : P → ℝ)
    {t tRep : ℝ} (delay : t ≤ tRep) {original repaired : U}
    (localLaw : (∀ p ∈ Q, chord p ≤ tRep) → repaired = original)
    (changed : repaired ≠ original) :
    ∃ p ∈ Q, t < chord p := by
  by_contra h
  exact changed (localLaw fun p hp =>
    le_trans (le_of_not_gt fun bad => h ⟨p, hp, bad⟩) delay)

variable [MeasurableSpace H] [NormedAddCommGroup F]

/-- A field-dependent signed summand u, with a deterministic envelope A,
charged once for each possible prescribed test. g is the norm of a
fixed residual word, before averaging. -/
theorem window_integral (μ : Measure H) (Q : Finset P) (flag : P → Set H)
    (u : H → F) (g : H → ℝ) (A B : ℝ) (hA : 0 ≤ A)
    (hu : Integrable u μ) (hg : ∀ h, 0 ≤ g h)
    (supp : ∀ h, u h ≠ 0 → ∃ p ∈ Q, h ∈ flag p)
    (env : ∀ h, ‖u h‖ ≤ A * g h)
    (test : ∀ p ∈ Q, Integrable ((flag p).indicator g) μ)
    (price : ∀ p ∈ Q, (∫ h, (flag p).indicator g h ∂μ) ≤ B) :
    (∫ h, ‖u h‖ ∂μ) ≤ A * (Q.card * B) := by
  classical
  have hi : Integrable (fun h => ∑ p ∈ Q, (flag p).indicator g h) μ :=
    integrable_finset_sum _ test
  have hpos (h : H) (p : P) (_ : p ∈ Q) : 0 ≤ (flag p).indicator g h := by
    by_cases hp : h ∈ flag p
    · simpa [hp] using hg h
    · simp [hp]
  calc
    _ ≤ ∫ h, A * (∑ p ∈ Q, (flag p).indicator g h) ∂μ := by
      apply integral_mono hu.norm (hi.const_mul A)
      intro h
      by_cases hz : u h = 0
      · simp only [hz, norm_zero]
        exact mul_nonneg hA (Finset.sum_nonneg (hpos h))
      obtain ⟨p, hp, he⟩ := supp h hz
      refine (env h).trans (mul_le_mul_of_nonneg_left ?_ hA)
      simpa only [Set.indicator_of_mem he] using Finset.single_le_sum (hpos h) hp
    _ = A * ∑ p ∈ Q, (∫ h, (flag p).indicator g h ∂μ) := by
      rw [integral_const_mul, integral_finset_sum _ test]
    _ ≤ A * (Q.card * B) := by
      apply mul_le_mul_of_nonneg_left _ hA
      simpa using Finset.sum_le_sum price

/-- A finite list can index bonds, anchored coefficient rows and external
occurrences together. k is the actual simultaneous upper bound on their
individual window counts at THIS cutoff. -/
theorem repair_sum (μ : Measure H) (labels : Finset L) (Q : L → Finset P)
    (flag : P → Set H) (u : L → H → F) (g : L → H → ℝ) (A : L → ℝ)
    (k : ℕ) (B : ℝ) (hB : 0 ≤ B) (count : ∀ i ∈ labels, (Q i).card ≤ k)
    (hA : ∀ i ∈ labels, 0 ≤ A i) (hu : ∀ i ∈ labels, Integrable (u i) μ)
    (hg : ∀ i ∈ labels, ∀ h, 0 ≤ g i h)
    (supp : ∀ i ∈ labels, ∀ h, u i h ≠ 0 → ∃ p ∈ Q i, h ∈ flag p)
    (env : ∀ i ∈ labels, ∀ h, ‖u i h‖ ≤ A i * g i h)
    (test : ∀ i ∈ labels, ∀ p ∈ Q i, Integrable ((flag p).indicator (g i)) μ)
    (price : ∀ i ∈ labels, ∀ p ∈ Q i, (∫ h, (flag p).indicator (g i) h ∂μ) ≤ B) :
    (∫ h, ‖∑ i ∈ labels, u i h‖ ∂μ) ≤ (∑ i ∈ labels, A i) * (k * B) := by
  have hi : Integrable (fun h => ∑ i ∈ labels, u i h) μ :=
    integrable_finset_sum _ hu
  have hn : ∀ i ∈ labels, Integrable (fun h => ‖u i h‖) μ :=
    fun i h => (hu i h).norm
  calc
    _ ≤ ∫ h, ∑ i ∈ labels, ‖u i h‖ ∂μ :=
      integral_mono hi.norm (integrable_finset_sum _ hn) (fun _ => norm_sum_le _ _)
    _ = ∑ i ∈ labels, (∫ h, ‖u i h‖ ∂μ) := integral_finset_sum _ hn
    _ ≤ (∑ i ∈ labels, A i) * (k * B) := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun i h => ?_
      exact (window_integral μ (Q i) flag (u i) (g i) (A i) B (hA i h) (hu i h)
        (hg i h) (supp i h) (env i h) (test i h) (price i h)).trans
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          (Nat.cast_le.mpr (count i h)) hB) (hA i h))

end XuGap.Sprint28
end

#print axioms XuGap.Sprint28.repaired_flag
#print axioms XuGap.Sprint28.window_integral
#print axioms XuGap.Sprint28.repair_sum
