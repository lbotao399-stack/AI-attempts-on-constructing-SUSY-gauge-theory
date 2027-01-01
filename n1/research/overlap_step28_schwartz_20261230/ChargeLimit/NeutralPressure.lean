import ChargeLimit.NeutralQuadratic

/-! The pressure contribution survives restriction to zero index.
A nonzero-index background also has zero massless vacuum density. -/
noncomputable section
open Paper
open scoped Matrix
namespace ChargeLimit.Neutral
open ScalarMass (scalar moment pairsCount)
open Center (undo convertRaw delta)
open Contact (C weighted)
open Finite (IndexWindow MatrixZ letters)
open Sector (Homogeneous charge Degree)
variable {N : ℕ+} {j : ℕ} {X Y : Grassmann N} {p q : Component N}
  {β : ℝ} {κ : SU2 → ℝ} {U : GaugeField (N*2)} {u v : Bool}

open ScalarMass (term)
open Sector (index)

open MeasureTheory Filter
open Minor (fermionic)
open ScalarMass (term_nonneg term_integrable)

open ScalarMass (mass source low)
open Pressure (rate)
variable {z x y s : ℝ}

theorem pressure (β : ℝ) (hc : IsCutoff κ) (hw : IndexWindow N κ) (hN : 3 ≤ N.val)
    (U : GaugeField (N*2)) :
    (second (pairsCount N) + rate N) * term β κ 0 U ≤ weight β κ U := by
  rw [weight_eq β hc hw]
  by_cases hi : index U = 0
  · rw [if_pos hi]
    exact quadratic β hc hw hN U
  have hv : term β κ 0 U = 0 := by
    apply Complex.ofReal_injective
    rw [← zeroth β hc,degree_zero hw (Degree.one 2) hi,Complex.ofReal_zero]
  rw [if_neg hi,hv,mul_zero]

theorem integrated (β : ℝ) (hc : IsCutoff κ) (hw : IndexWindow N κ) (hN : 3 ≤ N.val) :
    second (pairsCount N) + rate N ≤ coefficient N β κ := by
  have he := integral_mono ((term_integrable N β hc 0).const_mul
    (second (pairsCount N) + rate N)) (integrable N β hc) (pressure β hc hw hN)
  have hg := div_le_div_of_nonneg_right he (Minor.comparison N β hc).1.le
  rw [integral_const_mul,mul_div_assoc] at hg
  change (second _ + _) * ScalarMass.mean N β κ 0 ≤ coefficient N β κ at hg
  rwa [ScalarMass.mean_zero N β hc,mul_one] at hg

theorem reading_eq (β : ℝ) (hc : IsCutoff κ) (hw : IndexWindow N κ) :
    reading N β κ = ((coefficient N β κ - second (pairsCount N) : ℝ):ℂ) := by
  rw [second,Complex.ofReal_sub,measurement β hc hw]
  push_cast
  ring

theorem extensive (β : ℝ) (hc : IsCutoff κ) (hw : IndexWindow N κ) (hN : 3 ≤ N.val) :
    rate N ≤ (reading N β κ).re := by
  rw [reading_eq β hc hw,Complex.ofReal_re]
  linarith [integrated β hc hw hN]

end ChargeLimit.Neutral
