import ChargeLimit.ProbeLogCompare
import ChargeLimit.TurnLength
import ChargeLimit.JetGaugeLimit

/-! Uniform tangent estimates for the minimizing field in the total angle norm, including the zero direction. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Laplace.Probe

open scoped ContDiff

open Haar (Links law Edge)
open TreeHaar (Free fill)
open Force (chord Face faces)
open Chart (Box field slot link)
open Tree (Mat Vec)
open FreeHessian (shifted readL)
variable {N : ℕ+} {β r R s C K D κ : ℝ} {c : SU2 → ℝ} {X W : Chart.Field N}
  {V : GaugeField N} {Y : Links (Free N)} {p : Face N}
open Gibbs (m m_pos distSq dist_nonneg)
variable {H : Force.Collar c}
variable {J : Constants H} {t u : ℝ} {Z : Chart.Field N} {U : GaugeField N}
open Chart (Bounds encode)
open Chart.Bounds.Modulus (budget budget_pos opt_bound)
open Chart.Coordinates (total_small data classical Control)
open ComplexLink (length_nonneg length_sq length_norm length_scale)
open Fluctuation (center rateShift shift)
variable {A : Tree.Links N} {L : Bounds c} {M : ℝ}


def velocity (A : Tree.Links N) := encode (Forest.optimum N A)

lemma velocity_scale (A : Tree.Links N) (t : ℝ) : velocity (t • A) = t • velocity A := by
  rw [velocity,map_smul]
  rfl

lemma sq_bound (h : Chart.sq X ≤ r^2) (hr : 0 ≤ r) : ‖X‖ ≤ r := by
  refine (pi_norm_le_iff_of_nonneg hr).mpr (fun i => ?_)
  rw [Real.norm_eq_abs,← Real.sqrt_sq_eq_abs]
  exact (Real.sqrt_le_sqrt ((Finset.single_le_sum (f:=fun j => X j ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ i)).trans h)).trans_eq (Real.sqrt_sq hr)

lemma speed_bound (L : Bounds c) (hM : Real.sqrt (budget L) ≤ M) (A : Tree.Links N) :
    Chart.sq (velocity A) ≤ (M * ComplexLink.length A)^2 := by
  have hp := budget_pos (L:=L)
  have hu := pow_le_pow_left₀ (Real.sqrt_nonneg _) hM 2
  rw [Real.sq_sqrt hp.le] at hu
  rw [mul_pow]
  exact (opt_bound L A).trans ((mul_le_mul_of_nonneg_right hu
    (Chart.Coordinates.total_nonneg _)).trans_eq (by rw [length_sq]))

lemma bend (L : Bounds c) (hM : Real.sqrt (budget L) ≤ M) (hD : 0 < D)
    (hd : D ≤ M) (h : Chart.sq (X - velocity A) ≤ (D * ‖A‖)^2 * Chart.sq (velocity A)) :
    ‖X - velocity A‖ ≤ (M * ComplexLink.length A)^2 := by
  have hm := hD.le.trans hd
  have hl := mul_le_mul hd (length_norm A) (norm_nonneg _) hm
  apply sq_bound _ (sq_nonneg _)
  rw [pow_two ( (M * ComplexLink.length A)^2)]
  exact h.trans (mul_le_mul (pow_le_pow_left₀ (mul_nonneg hD.le (norm_nonneg _)) hl 2)
    (speed_bound L hM A) (Chart.nonneg _) (sq_nonneg _))

def Curves (r M : ℝ) := ∀ {N : ℕ+} (A : Tree.Links N) (t : ℝ),
  |t| * ComplexLink.length A < r → ∃ X : Chart.Field N,
    field X = fill (Tree.lift A t) (center (Tree.lift A t)) ∧
    Tangent X (velocity A) (M * ComplexLink.length A) t

end ChargeLimit.Laplace.Probe
