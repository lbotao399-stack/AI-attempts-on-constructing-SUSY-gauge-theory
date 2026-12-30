import Mathlib

noncomputable section
open Filter MeasureTheory Set

namespace OriginalActualFibreVacuumGroup851

variable {Λ G H : Type*} [MeasurableSpace Λ] [TopologicalSpace G]
  [NormedAddCommGroup H] (μ : Measure Λ)
  {F : Λ → Type*} [∀ l, NormedAddCommGroup (F l)]

/-- Same-original-vacuum descent. The integrated squared norm is the
actual RN Gram identity for the original global vacuum and the same
decomposed group word. Only a dense *countable* original group roster
is used to take the common conull set. Strong continuity on each
actual fibre extends this to every group element. -/
theorem fibreFixedAll (g : ℕ → G) (hd : DenseRange g)
    (Ω : H) (UΩ : G → H) (Ωf : ∀ l, F l)
    (UfΩ : ∀ l, G → F l)
    (hfixed : ∀ n, UΩ (g n) = Ω)
    (hcont : ∀ᵐ l ∂μ, Continuous (UfΩ l))
    (hint : ∀ n, Integrable (fun l => ‖UfΩ l (g n) - Ωf l‖ ^ 2) μ)
    (hread : ∀ n, (∫ l, ‖UfΩ l (g n) - Ωf l‖ ^ 2 ∂μ) =
      ‖UΩ (g n) - Ω‖ ^ 2) :
    ∀ᵐ l ∂μ, ∀ a : G, UfΩ l a = Ωf l := by
  have h0 (n : ℕ) : ∀ᵐ l ∂μ, UfΩ l (g n) = Ωf l := by
    have he : (∫ l, ‖UfΩ l (g n) - Ωf l‖ ^ 2 ∂μ) = 0 := by
      rw [hread n, hfixed n, sub_self, norm_zero, zero_pow (by decide : 2 ≠ 0)]
    have hz := (integral_eq_zero_iff_of_nonneg (fun l => sq_nonneg _) (hint n)).mp he
    filter_upwards [hz] with l hl
    have hn : ‖UfΩ l (g n) - Ωf l‖ = 0 := by
      change ‖UfΩ l (g n) - Ωf l‖ ^ 2 = 0 at hl
      nlinarith [norm_nonneg (UfΩ l (g n) - Ωf l)]
    exact sub_eq_zero.mp (norm_eq_zero.mp hn)
  have all : ∀ᵐ l ∂μ, ∀ n, UfΩ l (g n) = Ωf l := ae_all_iff.mpr h0
  filter_upwards [all, hcont] with l h hcontinuous
  intro a
  have hc : IsClosed {x : G | UfΩ l x = Ωf l} := isClosed_eq hcontinuous continuous_const
  have hsub : Set.range g ⊆ {x : G | UfΩ l x = Ωf l} := by
    rintro _ ⟨n,rfl⟩
    exact h n
  have hcl := closure_minimal hsub hc
  rw [hd.closure_range] at hcl
  exact hcl (Set.mem_univ a)

#print axioms fibreFixedAll

end OriginalActualFibreVacuumGroup851
