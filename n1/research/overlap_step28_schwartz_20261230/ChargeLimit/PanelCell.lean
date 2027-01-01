import ChargeLimit.PanelFirst

/-! Entrywise perturbation by the local incidence pattern, prior to summing a row. -/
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

lemma ray_regular (X : Chart.Field N) (t : ℝ) : LogDet.Smooth (ray X) t := by
  have hh : ContDiff ℝ ∞ (fun t : ℝ => t • X) := contDiff_id.smul contDiff_const
  exact fun i j => ((panel_smooth i j).comp hh).contDiffAt.of_le
    (WithTop.coe_le_coe.mpr (le_top (a:=(2:ENat))))

lemma variation (h : Uniform M) (hm : 0 ≤ M) (hx : ‖X‖ ≤ 1) (i j : I N) :
    |(panel X - H N) i j| ≤ ∑ p ∈ stars i, if j ∈ touched p then M*‖X‖ else 0 := by
  obtain ⟨t,ht,e⟩ := Chart.Bounds.mvt (f:=fun s => ray X s i j)
    (g:=fun s => speed (ray X) s i j) (fun s _ => (ray_regular X s).has i j)
  rw [show ray X 1 = panel X by rw [ray,one_smul],
    show ray X 0 = H N by rw [ray,zero_smul,panel_zero],first_ray] at e
  have hs : stars i ⊆ faces N := fun _ hp => Force.on_face hp
  rw [Matrix.sub_apply,e,← Finset.sum_subset hs (f:=fun p => firstTerm X p i j t)
    (fun p hp hn => move_absent (Or.inl (mt (active hp).mpr hn)) X t)]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro p _
  split
  · exact (move_first h hx (Ioo_subset_Icc_self ht) p i j).trans
      (mul_le_mul_of_nonneg_left (Chart.read_le (N:=N) p X) hm)
  rename_i hj
  rw [move_absent (Or.inr hj),abs_zero]

end ChargeLimit.FreeHessian
