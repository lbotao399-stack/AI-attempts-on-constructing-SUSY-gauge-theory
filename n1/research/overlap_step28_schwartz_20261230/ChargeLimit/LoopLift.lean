import ChargeLimit.LoopPoint
import ChargeLimit.LoopShift
import ChargeLimit.CubicTheorem

/-! Uniform expansion on the entire stationary branch, prior to assuming global minimality. -/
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

open Chart.Bounds.Modulus (budget budget_pos opt_bound)
open Chart.Coordinates (total_nonneg total_smul total_norm)
open Fluctuation (coarse gaugePotential)

def leading (c : SU2 → ℝ) (A : Tree.Links N) :=
  quad c N (Chart.encode (Forest.optimum N A)) (Chart.encode (Forest.optimum N A))

def branch (L : Bounds c) (A : Tree.Links N) := jointCost c (L.lift 0 A)

theorem branch_cubic (L : Bounds c) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧ ∀ {N : ℕ+} (A : Tree.Links N), ‖A‖ ≤ δ →
      |branch L A - jointCost c (0:Chart.Field N) - leading c A| ≤
        C * ‖A‖ * Forest.mass A := by
  obtain ⟨a,C,ha,hc,h⟩ := fine_cubic L.valid
  obtain ⟨J,hj,k⟩ := quad_bound L.valid
  obtain ⟨U⟩ := L.modulus
  have hk := add_pos one_pos L.K_pos
  have hb := budget_pos (L:=L)
  refine ⟨min L.margin (min U.width a / (1+L.K)),
    (C+J*(4+(768*U.K)^2)/2)*(1+L.K)*budget L,
    lt_min L.margin_pos (div_pos (lt_min U.width_pos ha) hk),by positivity,?_⟩
  intro N A hA
  by_cases hz : A = 0
  · simp [hz,branch,L.lift_zero L.zero_le,leading,show Chart.encode (0:Tree.Links (N*2)) = 0 from rfl]
  obtain ⟨hm,hw⟩ := le_min_iff.mp hA
  obtain ⟨hr,hr'⟩ := le_min_iff.mp ((le_div_iff₀' hk).mp hw)
  have hp := mul_pos hk (norm_pos_iff.mpr hz)
  have hs : |(0:ℝ)| ≤ (1+L.K)*‖A‖ := by rw [abs_zero]; exact hp.le
  have hx := L.lift_small L.zero_le hm
  have hu := U.size hr hs hm hx
  exact (join k hj.le hu (opt_bound L A) hp (U.displacement hr hs hm le_rfl)
    hx hc.le (h _ (hx.trans hr'))).trans_eq (by ring)

end ChargeLimit.FreeHessian
