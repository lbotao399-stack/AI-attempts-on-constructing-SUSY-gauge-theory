import ChargeLimit.PanelSecond

/-! Global energy estimates at every point of the segment. -/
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

open TraceBound (rows cols)

lemma moving_sum (X : Chart.Field N) (i j : I N) (t : ℝ) :
    (speed (ray X) t i j)^2 ≤ 6 * ∑ p ∈ faces N, (firstTerm X p i j t)^2 := by
  let z (p : Face N) := firstTerm X p i j t
  have hs : stars i ⊆ faces N := fun _ hp => Force.on_face hp
  have he : (∑ p ∈ stars i, z p) = ∑ p ∈ faces N, z p :=
    Finset.sum_subset hs (fun p hp hn => move_absent (Or.inl (mt (active hp).mpr hn)) X t)
  rw [first_ray]
  change (∑ p ∈ faces N, z p)^2 ≤ 6 * ∑ p ∈ faces N, (z p)^2
  rw [← he]
  have hh : (∑ p ∈ stars i, z p)^2 ≤ ((stars i).card:ℝ) * ∑ p ∈ stars i, (z p)^2 :=
    sq_sum_le_card_mul_sum_sq
  rw [stars_six,Nat.cast_ofNat] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => sq_nonneg _)) (by norm_num))

lemma moving_first (h : Uniform M) (hx : ‖X‖ ≤ 1) (ht : t ∈ Icc (0:ℝ) 1) :
    TraceBound.size (speed (ray X) t) ≤ 6 * (144 * M^2 * (6 * Chart.sq X)) := by
  have he := sum_local (z:=fun p i j => (firstTerm X p i j t)^2) X (sq_nonneg M)
    (fun p i j => by
      rw [← sq_abs,← mul_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (move_first h hx ht p i j) _) (fun p i j hh => by rw [move_absent hh]; norm_num)
  apply le_trans _ (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 6))
  rw [TraceBound.size,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ => moving_sum X i j t

lemma moving_second (h : Uniform M) (hm : 0 ≤ M) (hx : ‖X‖ ≤ 1)
    (ht : t ∈ Icc (0:ℝ) 1) :
    TraceBound.total (speed (speed (ray X)) t) ≤ 144 * M * (6 * Chart.sq X) := by
  have he := sum_local (z:=fun p i j => |accel X p i j t|) X hm
    (accel_bound h hx ht) (fun p i j hh => by rw [accel_absent hh,abs_zero])
  apply le_trans _ he
  unfold TraceBound.total
  simp_rw [accel_ray]
  exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
    Finset.abs_sum_le_sum_abs _ _

end ChargeLimit.FreeHessian
