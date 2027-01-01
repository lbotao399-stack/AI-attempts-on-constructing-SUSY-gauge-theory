import ChargeLimit.LoopQuadratic

/-! The entire gauge correction at a prescribed fine background has a uniform cubic error. -/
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

variable {P : ℝ}

open Chart.Coordinates (classical data)
open Fluctuation (gaugeLoop gaugeForm)

theorem fine_cubic (hc : IsCutoff c) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧ ∀ {N : ℕ+} (X : Chart.Field N), ‖X‖ ≤ δ →
      |jointCost c X - jointCost c (0:Chart.Field N) - quad c N X X| ≤
        C * ‖X‖ * Chart.sq X := by
  obtain ⟨D⟩ := Chart.bounds hc
  obtain ⟨M,hm,h⟩ := uniform_ball
  obtain ⟨P,hp,k⟩ := uniform_third
  obtain ⟨r,J,hr,hj,hc'⟩ := local_bound hc
  refine ⟨min (width D M) r,coefficient3 D M P / 2 + 6*J,
    lt_min (width_pos D hm) hr,by have := coefficient3_pos D hm hp; positivity,?_⟩
  intro N X hx
  have hd := log_cubic D h hm k hp (hx.trans (min_le_left _ _))
  have ht := cut_error hc hc' hj (hx.trans (min_le_right _ _))
  rw [quad_diag,jointCost,jointCost,abs_le]
  constructor <;> linarith only [(abs_le.mp hd).1,(abs_le.mp hd).2,(abs_le.mp ht).1,(abs_le.mp ht).2]

end ChargeLimit.FreeHessian
