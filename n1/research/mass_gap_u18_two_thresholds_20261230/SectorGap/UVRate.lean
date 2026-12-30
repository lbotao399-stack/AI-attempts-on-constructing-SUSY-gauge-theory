import SectorGap.Concentration

/-!
# A common cutoff for a finite family of upper bounds

The index giving a favorable observation may vary with both the
column and the requested precision. The selected cutoff is common.
-/

noncomputable section
open scoped Topology
open Filter

namespace SectorGap.UV

theorem choose_rate {ι J : Type*} [Fintype ι] {Q : ℕ → ι → J → ℝ}
    (nz : ∀ q i j, 0 ≤ Q q i j)
    (cheap : ∀ i, ∃ C : ℝ, ∀ n : ℕ, ∃ j, ∀ᶠ q in atTop, Q q i j ≤ C / ((n : ℝ) + 1)) :
    ∃ (p : ℕ → ℕ) (_ : StrictMono p) (B : ℕ → ι → J),
      Tendsto (fun n => ∑ i, Q (p n) i (B n i)) atTop (𝓝 0) := by
  choose C h using cheap
  choose B k using fun n i => h i n
  have ok (n : ℕ) : ∀ᶠ q in atTop, ∀ i, Q q i (B n i) ≤ C i / ((n : ℝ) + 1) :=
    eventually_all.mpr (k n)
  obtain ⟨p,hp,f⟩ := extraction_forall_of_eventually ok
  refine ⟨p,hp,B,?_⟩
  have single (i : ι) : Tendsto (fun n => Q (p n) i (B n i)) atTop (𝓝 0) := by
    have t : Tendsto (fun n : ℕ => C i / ((n : ℝ) + 1)) atTop (𝓝 0) := by
      simpa only [← mul_div_assoc,mul_one,mul_zero]
        using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (C i)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds t
      (fun _ => nz _ _ _) (fun n => f n i)
  simpa only [Finset.sum_const_zero] using
    tendsto_finset_sum Finset.univ (fun i _ => single i)

end SectorGap.UV
#print axioms SectorGap.UV.choose_rate
