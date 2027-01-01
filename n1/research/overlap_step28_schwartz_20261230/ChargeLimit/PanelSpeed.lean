import ChargeLimit.PanelTrace

/-! The first matrix derivative has small row and column sums uniformly along the segment. -/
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

lemma first_rows (h : Uniform M) (hm : 0 ≤ M) (hx : ‖X‖ ≤ 1) (ht : t ∈ Icc (0:ℝ) 1) :
    rows (speed (ray X) t) (72 * M * ‖X‖) := by
  intro i
  have he (j : I N) :
      |speed (ray X) t i j| ≤ ∑ p ∈ stars i, if j ∈ touched p then M*‖X‖ else 0 := by
    have hs : stars i ⊆ faces N := fun _ hp => Force.on_face hp
    rw [first_ray,← Finset.sum_subset hs (f:=fun p => firstTerm X p i j t)
      (fun p hp hn => move_absent (Or.inl (mt (active hp).mpr hn)) X t)]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply Finset.sum_le_sum
    intro p _
    split
    · exact (move_first h hx ht p i j).trans
        (mul_le_mul_of_nonneg_left (Chart.read_le (N:=N) p X) hm)
    rename_i hj
    rw [move_absent (Or.inr hj),abs_zero]
  apply (Finset.sum_le_sum (s:=Finset.univ) (fun j _ => he j)).trans
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑ _p ∈ stars i, 12 * (M*‖X‖) := by
      apply Finset.sum_le_sum
      intro p _
      have he : ((touched p).card : ℝ) ≤ 12 := by exact_mod_cast touched_card p
      rw [← Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter,
        Finset.sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right he (by positivity)
    _ = _ := by rw [Finset.sum_const,stars_six,nsmul_eq_mul,Nat.cast_ofNat]; ring

lemma first_cols (h : Uniform M) (hm : 0 ≤ M) (hx : ‖X‖ ≤ 1) (ht : t ∈ Icc (0:ℝ) 1) :
    cols (speed (ray X) t) (72 * M * ‖X‖) := by
  intro j
  have he (i : I N) : speed (ray X) t i j = speed (ray X) t j i := by
    have hh : (fun s => ray X s i j) = fun s => ray X s j i := by
      funext s
      change (panel (s • X)).transpose j i = _
      rw [symmetry]; rfl
    exact congrArg (fun g : ℝ → ℝ => _root_.deriv g t) hh
  simp_rw [he]
  exact first_rows h hm hx ht j

end ChargeLimit.FreeHessian
