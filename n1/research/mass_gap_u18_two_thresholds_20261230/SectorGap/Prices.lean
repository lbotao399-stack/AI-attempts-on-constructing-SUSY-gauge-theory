import SectorGap.PointTests
import SectorGap.Deterministic

/-!
# A deterministic sequence of price tests

Index the given price bounds by 1, 2, 4, 8, … . The indices refer to
the accuracy requested of the tests. There is no dyadic restriction on
the physical distances, the reflected separations or the lattice cutoff.
-/

noncomputable section
open Filter MeasureTheory
open scoped Topology

namespace SectorGap.Point

theorem dyadic : Summable (fun n : ℕ => Profiles.width (2^n)) := by
  have a := summable_geometric_of_lt_one
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (1:ℝ)/2 < 1)
  refine Summable.of_nonneg_of_le (fun _ => (Profiles.width_pos _).le) ?_ a
  intro n
  unfold Profiles.width
  rw [div_pow,one_pow]
  push_cast
  exact one_div_le_one_div_of_le (by positivity) (le_add_of_nonneg_right zero_le_one)

variable {Λ : Type*} [MeasurableSpace Λ] {μ : Measure Λ}
  {I : Type*} [Fintype I] {Y : I → ℕ → Λ → ℂ} {c : I → ℂ} {cost : ℕ → I → ℝ}

theorem aggregate (bound : ∀ q, ∑ i, cost q i ≤ Profiles.width q)
    (h : ∀ i q, Integrable (fun a => ‖c i - Y i q a‖^2) μ ∧
      (∫ a, ‖c i - Y i q a‖^2 ∂μ) ≤ cost q i) :
    ∃ ns : ℕ → ℕ, StrictMono ns ∧
      ∀ᵐ a ∂μ, ∀ i, Tendsto (fun j => Y i (ns j) a) atTop (𝓝 (c i)) := by
  have m : StrictMono (fun n : ℕ => (2:ℕ)^n) := fun _ _ h => pow_lt_pow_right₀ (by decide) h
  exact ⟨_,m,(schedule bound h (fun n => 2^n) dyadic).mono
    fun _ a i => value_of_summable (a i)⟩

end SectorGap.Point

#print axioms SectorGap.Point.dyadic
#print axioms SectorGap.Point.aggregate
