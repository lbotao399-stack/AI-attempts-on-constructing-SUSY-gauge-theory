import AnnularSeed

/-!
# Finite superpositions with varying bounded scalar weights
-/
noncomputable section
open Filter Topology Set
open scoped Classical
namespace XuGap.AnnularTransfer
open NativeSchwartz

set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 250000

variable {I V : Type} [AddCommGroup V] [Module ℂ V]
    {P₀ : Separated I V} {A₀ : SiteData I V} {s : ℕ → ℝ}

theorem variable_sum (seed : SeedBound P₀ A₀ s) {α : Type} (S : Finset α)
    (h : α → Family s) (c : α → ℕ → ℂ)
    (bd : ∀ j ∈ S, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop, ‖c j n‖ ≤ C)
    (v O : V) :
    Coefficients P₀ s (fun n i =>
      annularMeasurement A₀ s O (∑ j ∈ S, c j n • (h j).val n) v n i) := by
  have all := (seed_iff P₀ A₀ s).mp seed
  have aux (T : Finset α) (sub : T ⊆ S) :
      Fits P₀ s (∑ j ∈ T, fun n => c j n • measurement A₀ s v O (h j).val n) := by
    induction T using Finset.induction_on with
    | empty => rw [Finset.sum_empty]; exact fits_zero _ _
    | @insert j T hj ih =>
      obtain ⟨C,pos,b⟩ := bd j (sub (Finset.mem_insert_self _ _))
      rw [Finset.sum_insert hj]
      exact fits_add (fits_bounded (from_coefficients (all (h j) v O)) (c j) C pos b)
        (ih ((Finset.subset_insert j T).trans sub))
  have eq : (fun n i => annularMeasurement A₀ s O
      (∑ j ∈ S, c j n • (h j).val n) v n i) =
      ∑ j ∈ S, fun n => c j n • measurement A₀ s v O (h j).val n := by
    funext n i
    simp [map_sum, Finset.sum_apply, LinearMap.sum_apply, measurement]
  rw [eq]
  exact to_coefficients (aux S (Finset.Subset.refl _))

theorem family_fit (seed : SeedBound P₀ A₀ s) (hs : Tendsto s atTop (𝓝 0))
    (h : Family s) (v O : V) :
    ∃ (E : Submodule ℂ V) (_ : FiniteDimensional ℂ E) (Y : ℕ → E),
      ∀ i, Tendsto (fun n => annularMeasurement A₀ s O (h.val n) v n i -
        P₀.eval i (Y n)) atTop (𝓝 0) := by
  obtain ⟨E,fd,Y,mem,hit⟩ := flux (from_coefficients ((seed_iff P₀ A₀ s).mp seed h v O)) hs
  exact ⟨E,fd,fun n => ⟨Y n,mem n⟩,hit⟩

#print axioms XuGap.AnnularTransfer.variable_sum
#print axioms XuGap.AnnularTransfer.family_fit
end XuGap.AnnularTransfer
