import RateSpace

/-!
# Uniform estimates on a finite cover of the index set

The index of the largest charge can vary with the tuple.
-/
noncomputable section
open Filter
open scoped Filter
namespace LocalCharge
variable {I E : Type} [AddCommGroup E] [Module ℂ E]

variable {P : Gauge E} {f : Filter I} {B r : I → ℝ} {x : I → E}

theorem Gauge.Small.cover {κ : Type} (s : Finset κ) (A : κ → Set I)
    (hr : ∀ᶠ i in f, 0 ≤ r i) (hc : ∀ᶠ i in f, ∃ j ∈ s, i ∈ A j)
    (h : ∀ j ∈ s, P.Small (f ⊓ 𝓟 (A j)) B r x) : P.Small f B r x := by
  intro k m
  classical
  choose! C hp bound using fun j hj => h j hj k m
  have all : ∀ᶠ i in f, ∀ j ∈ s, i ∈ A j → B i ^ m * P.p k (x i) ≤ C j * r i :=
    (s.eventually_all).mpr fun j hj => eventually_inf_principal.mp (bound j hj)
  refine ⟨∑ j ∈ s, C j, Finset.sum_nonneg hp, ?_⟩
  filter_upwards [hr, hc, all] with i ri hi ha
  obtain ⟨j,hj,ij⟩ := hi
  exact (ha _ hj ij).trans (mul_le_mul_of_nonneg_right
    (Finset.single_le_sum hp hj) ri)

theorem Gauge.Small.limit (hr : Tendsto r f (nhds 0)) (hx : P.Small f B r x) (k : ℕ) :
    Tendsto (fun i => P.p k (x i)) f (nhds 0) := by
  obtain ⟨C, _, h⟩ := hx k 0
  have lim := hr.const_mul C
  rw [mul_zero] at lim
  exact squeeze_zero' (.of_forall fun i => P.nonneg k (x i))
    (by simpa only [pow_zero, one_mul] using h) lim

#print axioms LocalCharge.Gauge.Small.cover
#print axioms LocalCharge.Gauge.Small.limit
end LocalCharge
