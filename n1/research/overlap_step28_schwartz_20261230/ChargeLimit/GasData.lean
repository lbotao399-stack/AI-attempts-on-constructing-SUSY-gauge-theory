import ChargeLimit.GasCube
import ChargeLimit.GasProduct

/-! The five estimates for quantitative Laplace comparison and the common gap for the physical phase. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Saddle

open Haar (Links law Edge)
open TreeHaar (Free fill)
open Force (chord)
open Chart.Coordinates (distance)
variable {E : Type} [Fintype E] {N : ℕ+} {β r R s κ : ℝ} {c : SU2 → ℝ}

open LocalHaar (Space put get)
open Chart (diag hessian)
variable {x : Links E} {u : Space E} {A q : Links E → ℝ} {a t M : ℝ}

open Asymptotic (Phase form cost increment gaussianMass dim normal)
variable {v : Space E} {δ ρ K B L : ℝ}

open Chart (Bounds)
open Chart.Coordinates (Control classical data)
open Forest (linkSq)
open Fluctuation (energy amplitude center)
variable {V : GaugeField N} {D : Bounds c} (T : Control D)

structure Constants where
  r : ℝ
  pos : 0 < r
  small : r ≤ 1
  K : ℝ
  large : 0 < K
  M : ℝ
  mpos : 0 < M
  L : ℝ
  lpos : 0 < L

structure Model (C : Constants) (A q : Links E → ℝ) where
  phase : Phase A
  fixed : phase.K = C.K
  cont : Continuous q
  nn : ∀ x, 0 ≤ q x
  live : 0 < q 1
  error : ∀ u : Space E, ‖u‖ ≤ C.r →
    |increment A (put u) - form A u / 2| ≤ C.M * ‖u‖ * Asymptotic.size u
  weight : ∀ u : Space E, ‖u‖ ≤ C.r → 0 < q (put u) ∧
    |Real.log (q (put u)) - Real.log (q 1)| ≤ C.L * (Fintype.card E:ℝ) * ‖u‖

def physical (h : linkSq chord V < T.radius) : Phase (energy V) where
  cont := Fluctuation.energy_cont V
  smooth := (Fluctuation.smooth V).contDiffAt
  K := 4 * T.constant
  pos := mul_pos (by norm_num) T.constant_pos
  gap F := by
    have hp := T.classical_gap h (TreeHaar.product V (center V * F))
    rw [(TreeHaar.fixed _ _).reduce_eq,← Fluctuation.identify T h,
      Gibbs.exact_distance,Fluctuation.translated,Tree.wilson] at hp
    rw [increment,Fluctuation.origin,energy,Laplace.action]
    linarith only [hp]

lemma lift_norm {X : Chart.Field N} (hr : 0 < r) (hs : Chart.sq X ≤ r^2) : ‖X‖ ≤ r := by
  refine (pi_norm_le_iff_of_nonneg hr.le).mpr fun i => ?_
  have hh := (Finset.single_le_sum (f:=fun j => X j ^ 2) (fun _ _ => sq_nonneg _)
    (Finset.mem_univ i)).trans hs
  rw [Real.norm_eq_abs]
  exact le_of_sq_le_sq (by rwa [sq_abs]) hr.le

end ChargeLimit.Saddle
