import FourierPrice

noncomputable section
namespace Overlap.GraphCondition
set_option maxHeartbeats 1000000


variable {E F H : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
  [NormedAddCommGroup H]

/-- The error is paid in the stronger norm. The leading term only
    sees the weaker norm of the sum. -/
theorem projected_bound (P : E →+ F) (C : ℝ)
    (hp : ∀ z, ‖P z‖ ≤ C*‖z‖) (x : E) (f : F)
    {δ : ℝ} (he : ‖f - P x‖ ≤ δ) :
    ‖f‖ ≤ C*‖x‖ + δ := by
  calc
    ‖f‖ = ‖P x + (f - P x)‖ := by rw [add_sub_cancel]
    _ ≤ _ := (norm_add_le _ _).trans (add_le_add (hp x) he)

theorem pair_bound (P : E →+ F) (C : ℝ)
    (hp : ∀ z, ‖P z‖ ≤ C*‖z‖) (x y : E) (f g : F)
    {δ η : ℝ} (hx : ‖f-P x‖ ≤ δ) (hy : ‖g-P y‖ ≤ η) :
    ‖f-g‖ ≤ C*‖x-y‖ + (δ+η) := by
  apply projected_bound P C hp
  rw [map_sub, show f-g-(P x-P y) = f-P x-(g-P y) by abel]
  exact (norm_sub_le _ _).trans (add_le_add hx hy)

open Finset
variable {ι : Type*}

/-- Whole blocks commute with the chosen derivative, so smallness of
    the transposed sum suffices even if individual velocities are large. -/
theorem transposed (s : Finset ι) (P : E →+ F)
    (C : ℝ) (hp : ∀ z, ‖P z‖ ≤ C*‖z‖)
    (Q : ι → E →+ H) (D : ι → H →+ F)
    (hd : ∀ i z, ‖D i z‖ ≤ ‖z‖)
    (u v : ι → E) (f : ι → H) (δ : ι → ℝ)
    (hc : ∀ i ∈ s, P (v i) = D i (Q i (u i)))
    (he : ∀ i ∈ s, ‖f i - Q i (u i)‖ ≤ δ i) :
    ‖∑ i ∈ s, D i (f i)‖ ≤ C*‖∑ i ∈ s, v i‖ + ∑ i ∈ s, δ i := by
  apply projected_bound P C hp
  rw [map_sum, ← sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  refine sum_le_sum ?_
  intro i hi
  rw [hc i hi, ← map_sub]
  exact (hd i _).trans (he i hi)

theorem project_reproduction (P : F →+ F) (hP : ∀ f, P (P f) = P f)
    (T : H →+ F) (Q : H →+ H) (hQ : ∀ z, P (T (Q z)) = T (Q z))
    {C B : ℝ} (hC : 0 ≤ C) (hB : 0 ≤ B)
    (hp : ∀ f, ‖P f‖ ≤ C*‖f‖) (ht : ∀ z, ‖T z‖ ≤ B*‖z‖)
    {z : H} {η : ℝ} (he : ‖z-Q z‖ ≤ η) :
    ‖T z-P (T z)‖ ≤ (1+C)*(B*η) ∧ P (T z-P (T z)) = 0 := by
  have hu : ‖T (z-Q z)‖ ≤ B*η :=
    (ht _).trans (mul_le_mul_of_nonneg_left he hB)
  constructor
  · rw [show T z-P (T z) = T (z-Q z)-P (T (z-Q z)) by
          rw [map_sub, map_sub, hQ]; abel, add_mul, one_mul]
    exact (norm_sub_le _ _).trans
      (add_le_add hu ((hp _).trans (mul_le_mul_of_nonneg_left hu hC)))
  · rw [map_sub, hP, sub_self]

theorem paired_change {C δ η : ℝ} (x y : E)
    (P : E →+ F) (hp : ∀ z, ‖P z‖ ≤ C*‖z‖)
    (f g : F) (hx : ‖f-P x‖ ≤ δ) (hy : ‖g-P y‖ ≤ η)
    (h : x = y) : ‖f-g‖ ≤ δ+η := by
  simpa [h] using pair_bound P C hp x y f g hx hy

#print axioms Overlap.GraphCondition.projected_bound
#print axioms Overlap.GraphCondition.pair_bound
#print axioms Overlap.GraphCondition.transposed
#print axioms Overlap.GraphCondition.project_reproduction
#print axioms Overlap.GraphCondition.paired_change

end Overlap.GraphCondition
