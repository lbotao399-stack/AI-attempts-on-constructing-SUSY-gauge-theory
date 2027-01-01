import ChargeLimit.ShellAxes

/-! Absolute row estimates and exact contractions restricted to free cells. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.FreeHessian

open Haar (Links law Edge)
open TreeHaar (Free fill)
open Force (chord)
open Chart.Coordinates (distance)
variable {E : Type} [Fintype E] {N : ℕ+} {β r R s κ : ℝ} {c : SU2 → ℝ}

open Chart (Bounds)
open Chart.Coordinates (Control weighted)
open Forest (linkSq)
variable {V : GaugeField N} {F G : Links (Free N)}

open Chart (Field Index Near mask unit hessian action diag line block massRow farRow far)
open Asymptotic.Gaussian (Axis basis matrix determinant)
open Fluctuation (energy center)
open LocalHaar (put)

variable {i j : I N} (L : Bounds c)

lemma restrict_sum (g : Index N → ℝ) (h : Chart.Free g) :
    ∑ k : I N, g (idx N k) = ∑ x, g x := by
  rw [← Finset.sum_image (idx N).injective.injOn]
  refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi => h i ?_
  by_contra he
  obtain ⟨k,rfl⟩ := complete i he
  exact hi (Finset.mem_image.mpr ⟨k,Finset.mem_univ _,rfl⟩)

lemma restrict_le (g : Index N → ℝ) (h : ∀ i, 0 ≤ g i) (S : Finset (I N))
    (D : Finset (Index N)) (hs : ∀ i ∈ S, idx N i ∈ D) :
    ∑ k ∈ S, g (idx N k) ≤ ∑ x ∈ D, g x := by
  rw [← Finset.sum_image (idx N).injective.injOn]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hs)
    (fun _ _ _ => h _)

lemma compose (M : Field N →L[ℝ] Field N) {X : Field N} (h : Chart.Free X) (i : I N) :
    (∑ j : I N, M (unit (idx N j)) (idx N i) * X (idx N j)) = M X (idx N i) := by
  rw [Chart.represent M X]
  simp_rw [mul_comm (M _ _)]
  exact restrict_sum (fun k => X k * M (unit k) (idx N i))
    (fun k hk => by simp only [h k hk,zero_mul])

end ChargeLimit.FreeHessian
