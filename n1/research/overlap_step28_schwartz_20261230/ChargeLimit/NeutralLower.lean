import ChargeLimit.NeutralLift

/-! Use the uniform lower slope in squared physical mass before the
gauge integral. The zeroth coefficient may be exactly zero. -/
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

lemma zero_eq (β : ℝ) (hc : IsCutoff κ) (U : GaugeField (N*2)) :
    term β κ 0 U = MassBound.marginal β κ 0 U := by
  apply Complex.ofReal_injective
  rw [← zeroth β hc,MassBound.marginal_zero hc]
  change weighted β κ (fun _ => 1) U / massIntegral N = _
  rw [Contact.weighted_one β hc,mul_div_cancel_right₀ _ Paper.mass_ne]

lemma enough (N : ℕ+) : 2 ≤ pairsCount N := by
  have h := Susceptibility.dimension N
  exact_mod_cast (show 2 ≤ (pairsCount N:ℝ) by linarith)

theorem lower (β : ℝ) (hc : IsCutoff κ) (hN : 3 ≤ N.val)
    (hu : wilsonWeight β κ U ≠ 0) (hz : 0 < z) :
    (1 + (pairsCount N:ℝ)*z + (second (pairsCount N) + rate N)*z^2) * term β κ 0 U ≤
      wilsonWeight β κ U * (source (opposite N) (fermionLinks U)).eval z := by
  have hv := (wilsonFamily N β hc).regular U hu
  have hw : 0 ≤ wilsonWeight β κ U := (wilsonFamily N β hc).nonneg U
  have he := MassBound.vacuum_gap (opposite N) _ hv hN (le_refl (0:ℝ))
    (ScalarMass.range hz.le).1 (ScalarMass.range hz.le).2
  rw [zero_pow (by decide : 2 ≠ 0),sub_zero] at he
  refine (mul_le_mul_of_nonneg_right (second_bound _ (enough N) hz.le
    (by unfold rate; positivity)) (term_nonneg β hc 0 U)).trans ?_
  rw [zero_eq β hc,MassBound.marginal,ScalarMass.source_eval _ hv hz,ScalarMass.lifted]
  refine le_trans (le_of_eq ?_) (le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left he (pow_nonneg (by positivity : 0 ≤ 1+z) (pairsCount N)))
      hw) (le_refl _))
  ring

end ChargeLimit.Neutral
