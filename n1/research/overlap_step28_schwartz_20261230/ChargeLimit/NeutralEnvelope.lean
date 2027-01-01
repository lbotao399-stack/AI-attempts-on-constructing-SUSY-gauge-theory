import ChargeLimit.NeutralMeasure
import ChargeLimit.ScalarNormalized

/-! A finite price in which all coefficients have been restricted to
index zero, including the second one used to bound an odd pair. -/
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

open ScalarMass (cap)

def envelope (β : ℝ) (κ : SU2 → ℝ) (U : GaugeField (N*2)) :=
  cap 1 * ((term β κ 0 U + term β κ 1 U) + weight β κ U)

def cost (N : ℕ+) (β : ℝ) (κ : SU2 → ℝ) :=
  cap 1 * ((1 + (pairsCount N:ℝ)) + coefficient N β κ)

lemma cost_nonneg (β : ℝ) (hc : IsCutoff κ) (hw : IndexWindow N κ) :
    0 ≤ cost N β κ :=
  mul_nonneg (ScalarMass.cap_pos _).le (add_nonneg (by positivity) (between β hc hw).1)

lemma envelope_nonneg (β : ℝ) (hc : IsCutoff κ) (hw : IndexWindow N κ)
    (U : GaugeField (N*2)) : 0 ≤ envelope β κ U :=
  mul_nonneg (ScalarMass.cap_pos _).le
    (add_nonneg (add_nonneg (term_nonneg _ hc _ _) (term_nonneg _ hc _ _))
      (weight_le β hc hw U).1)

lemma same_envelope (β : ℝ) (hc : IsCutoff κ) (hw : IndexWindow N κ)
    (hi : index U = 0) :
    envelope β κ U = ScalarMass.envelope β κ 1 U := by
  simp only [envelope,ScalarMass.envelope,weight_eq β hc hw,if_pos hi]
  norm_num [Finset.sum_range_succ]

lemma finite (N : ℕ+) (β : ℝ) (hc : IsCutoff κ) :
    Integrable (envelope (N:=N) β κ) (gaugeMeasure (N*2)) :=
  (((term_integrable N β hc 0).add (term_integrable N β hc 1)).add
    (integrable N β hc)).const_mul _

theorem integrate (β : ℝ) (hc : IsCutoff κ) (hw : IndexWindow N κ) :
    (∫ U, envelope β κ U ∂gaugeMeasure (N*2)) / fermionic N β κ = cost N β κ := by
  have h₀ := term_integrable N β hc 0
  have h₁ := term_integrable N β hc 1
  rw [cost,← Susceptibility.first_mean β hc hw,← ScalarMass.mean_zero N β hc]
  unfold envelope coefficient ScalarMass.mean
  have h : Integrable (fun U => term β κ 0 U + term β κ 1 U) (gaugeMeasure (N*2)) := h₀.add h₁
  rw [integral_const_mul,integral_add h (integrable N β hc),
    integral_add h₀ h₁,mul_div_assoc,add_div,add_div]

end ChargeLimit.Neutral
