import ChargeLimit.NeutralKept
import ChargeLimit.NeutralFactor

/-! The restricted coefficient is integrable without an assumption
about the index function. Identify it by the full vacuum denominator. -/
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

def weight (β : ℝ) (κ : SU2 → ℝ) (U : GaugeField (N*2)) :=
  (density β κ U (kept N)).re

lemma weight_eq (β : ℝ) (hc : IsCutoff κ) (hw : IndexWindow N κ)
    (U : GaugeField (N*2)) :
    weight β κ U = if index U = 0 then term β κ 2 U else 0 := by
  rw [weight,filtered β hc hw]
  split <;> rfl

lemma weight_le (β : ℝ) (hc : IsCutoff κ) (hw : IndexWindow N κ)
    (U : GaugeField (N*2)) : 0 ≤ weight β κ U ∧ weight β κ U ≤ term β κ 2 U := by
  rw [weight_eq β hc hw]
  have h := term_nonneg β hc 2 U
  split <;> simp [h]

theorem integrable (N : ℕ+) (β : ℝ) (hc : IsCutoff κ) :
    Integrable (weight (N:=N) β κ) (gaugeMeasure (N*2)) := by
  have h := Susceptibility.input β hc (kept N)
  unfold LatticeWard.Readable at h
  exact (h.div_const (massIntegral N)).re

def coefficient (N : ℕ+) (β : ℝ) (κ : SU2 → ℝ) :=
  (∫ U, weight β κ U ∂gaugeMeasure (N*2)) / fermionic N β κ

theorem between (β : ℝ) (hc : IsCutoff κ) (hw : IndexWindow N κ) :
    0 ≤ coefficient N β κ ∧ coefficient N β κ ≤ ScalarMass.mean N β κ 2 := by
  have hp := (Minor.comparison N β hc).1.le
  exact ⟨div_nonneg (integral_nonneg fun U => (weight_le β hc hw U).1) hp,
    div_le_div_of_nonneg_right (integral_mono (integrable N β hc)
      (term_integrable N β hc 2) fun U => (weight_le β hc hw U).2) hp⟩

end ChargeLimit.Neutral
