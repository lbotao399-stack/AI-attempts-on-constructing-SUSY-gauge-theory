import ChargeLimit.MIDPaired
import ChargeLimit.MIDUnits

/-! Two-phase normalization of a quadratic error. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.HardStep

open Screening (probe shape wilsonCost)
open Fluctuation (shift signedShift gaugeForm signedForm)
open Saddle.Matching (wilsonAt signedAt)
variable {i j : Fin 4} {β : ℝ} {N : ℕ+} {c : SU2 → ℝ} {A : Tree.Links N}
open ComplexLink (length_sq length_nonneg)
variable {t : ℝ}

lemma mass_bound (i j : Fin 4) (s : Bool) (N : ℕ+) :
    Forest.mass (mode i j s N) ≤ (N.val:ℝ)^4 := by
  have h := pow_le_pow_left₀ (length_nonneg _) (size i j s N) 2
  rwa [length_sq,← pow_mul] at h

lemma paired_bound (n : 4 ≤ N.val) {f g : Tree.Links N → ℝ} {K : ℝ} (hk : 0 ≤ K)
    (h : ∀ s, |f (mode i j s N) - g (mode i j s N)| ≤ K * (N.val:ℝ)^2) :
    |paired i j N f - paired i j N g| ≤ 2 * K := by
  have hp := Screening.cost_pos (N:=N) (by omega)
  rw [paired,paired,← sub_div,abs_div,abs_of_pos hp,div_le_iff₀ hp,add_sub_add_comm]
  refine (abs_add_le _ _).trans ((add_le_add (h false) (h true)).trans ?_)
  have hc := mul_le_mul_of_nonneg_left (cost_lower n) hk
  linarith only [hc]

lemma mass_fourth (i j : Fin 4) (s : Bool) (N : ℕ+) (t : ℝ) {K : ℝ} (hk : 0 ≤ K) :
    K * t^2 * Forest.mass (mode i j s N)^2 ≤ K * (|t| * (N.val:ℝ)^3)^2 * (N.val:ℝ)^2 := by
  have ha := pow_le_pow_left₀ (show 0 ≤ Forest.mass (mode i j s N) by rw [← length_sq]; positivity)
    (mass_bound i j s N) 2
  refine (mul_le_mul_of_nonneg_left ha (mul_nonneg hk (sq_nonneg _))).trans_eq ?_
  rw [mul_pow (|t|),sq_abs]
  ring

end ChargeLimit.HardStep
