import ChargeLimit.VertexEstimates
import ChargeLimit.VertexSum

/-! Square summability of the velocity, absolute summability of the acceleration. -/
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

lemma sum_first (X : Chart.Field N) (i j : I N) :
    (speed (ray X) 0 i j)^2 ≤ 6 * ∑ p ∈ faces N, (firstTerm X p i j 0)^2 := by
  let z (p : Face N) := firstTerm X p i j 0
  have hs : stars i ⊆ faces N := fun _ hp => Force.on_face hp
  have he : (∑ p ∈ stars i, z p) = ∑ p ∈ faces N, z p :=
    Finset.sum_subset hs (fun p hp hn => no_first (Or.inl (mt (active hp).mpr hn)) X)
  rw [first_ray]
  change (∑ p ∈ faces N, z p)^2 ≤ 6 * ∑ p ∈ faces N, (z p)^2
  rw [← he]
  have hh : (∑ p ∈ stars i, z p)^2 ≤ ((stars i).card:ℝ) * ∑ p ∈ stars i, (z p)^2 :=
    sq_sum_le_card_mul_sum_sq
  rw [stars_six,Nat.cast_ofNat] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => sq_nonneg _)) (by norm_num))

lemma sum_local {z : Face N → I N → I N → ℝ} (X : Chart.Field N) (hm : 0 ≤ M)
    (h : ∀ p i j, z p i j ≤ M * ‖readL p X‖^2)
    (he : ∀ p i j, i ∉ touched p ∨ j ∉ touched p → z p i j = 0) :
    (∑ i, ∑ j, ∑ p ∈ faces N, z p i j) ≤ 144 * M * (6 * Chart.sq X) := by
  rw [shuffle]
  have hi : (∑ p ∈ faces N, ‖readL p X‖^2) ≤ 6 * Chart.sq X := by
    have ht := Chart.incidence X
    simp only [Chart.here_norm] at ht
    exact ht
  apply le_trans _ (mul_le_mul_of_nonneg_left hi (by positivity : 0 ≤ 144*M))
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro p _
  rw [mul_assoc]
  exact supported_sum (by positivity) (h p) (he p)

end ChargeLimit.FreeHessian
