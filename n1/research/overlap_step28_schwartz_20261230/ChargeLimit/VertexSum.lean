import ChargeLimit.VertexSupport

/-! At most twelve by twelve matrix entries contribute to the sum on a plaquette. -/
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

open Chart (Box sq link field slot)
open Force (Face faces visits)
open scoped ContDiff
variable {X Y Z : Chart.Field N} {p : Face N} {u v : U N} {t : ℝ}

open LogDet (speed)
variable {M : ℝ}

lemma supported_sum {z : I N → I N → ℝ} (hp : 0 ≤ M) (hb : ∀ i j, z i j ≤ M)
    (he : ∀ i j, i ∉ touched p ∨ j ∉ touched p → z i j = 0) :
    ∑ i, ∑ j, z i j ≤ 144 * M := by
  let S := touched p
  have ha : (S.card : ℝ) ≤ 12 := by exact_mod_cast touched_card p
  rw [← Finset.sum_subset (Finset.subset_univ S)
    (show ∀ i ∈ Finset.univ, i ∉ S → (∑ j, z i j) = 0 from
      fun i _ hi => Finset.sum_eq_zero fun j _ => he i j (Or.inl hi))]
  calc
    _ ≤ ∑ _i ∈ S, ∑ _j ∈ S, M := by
      apply Finset.sum_le_sum
      intro i _
      rw [← Finset.sum_subset (Finset.subset_univ S)
        (show ∀ j ∈ Finset.univ, j ∉ S → z i j = 0 from fun j _ hj => he i j (Or.inr hj))]
      exact Finset.sum_le_sum fun _ _ => hb _ _
    _ ≤ _ := by
      simp only [Finset.sum_const,nsmul_eq_mul]
      exact (mul_le_mul ha (mul_le_mul_of_nonneg_right ha hp) (by positivity)
        (by norm_num)).trans_eq (by ring)

lemma shuffle (z : Face N → I N → I N → ℝ) :
    (∑ i, ∑ j, ∑ p ∈ faces N, z p i j) =
    ∑ p ∈ faces N, ∑ i, ∑ j, z p i j := by
  rw [Finset.sum_comm (s:=faces N)]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_comm

end ChargeLimit.FreeHessian
