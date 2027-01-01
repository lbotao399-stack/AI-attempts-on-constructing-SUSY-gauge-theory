import ChargeLimit.IRLimit
import ChargeLimit.MatchContinuous
import ChargeLimit.SignedOperator

/-! Actual Haar responses at fixed coupling and fixed period. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.HardStep

open Screening (probe shape wilsonCost)
open Fluctuation (shift signedShift gaugeForm signedForm)
open Saddle.Matching (wilsonAt signedAt)
variable {i j : Fin 4} {β : ℝ} {N : ℕ+} {c : SU2 → ℝ} {A : Tree.Links N}

def mode (i j : Fin 4) (s : Bool) (N : ℕ+) : Tree.Links N :=
  probe i (shape (opposite N) j s)

def pulse (β : ℝ) (c : SU2 → ℝ) (A : Tree.Links N) :=
  β/4 * (Thermal.Vacuum.coefficient β c (Tree.lift A) -
    Thermal.Model.coefficient β c (Tree.lift A))

def raw (β : ℝ) (c : SU2 → ℝ) (A : Tree.Links N) (t : ℝ) :=
  β/4 * (Thermal.Vacuum.cost β c (Tree.lift A t) - Laplace.rate β c (Tree.lift A t)) / t^2

theorem exact (hc : IsCutoff c) (hb : 0 < β) (A : Tree.Links N) :
    pulse β c A = -Thermal.Vacuum.curvature (opposite N) (Tree.lift A) := by
  rw [pulse,Thermal.Vacuum.exact_coefficient hc (Thermal.Model.lifted A) (Tree.lifted A) hb]
  field_simp
  ring

theorem measured (hc : IsCutoff c) (hb : 0 < β) (A : Tree.Links N) :
    Tendsto (raw β c A) (𝓝[≠] 0) (𝓝 (pulse β c A)) := by
  have h := Thermal.Vacuum.fixed_temperature hc (Thermal.Model.lifted A) (Tree.lifted A) hb
  have g := Thermal.Model.fixed_temperature hc (Thermal.Model.lifted A) (Tree.lifted A) hb
  rw [pulse,Thermal.Vacuum.exact_coefficient hc (Thermal.Model.lifted A) (Tree.lifted A) hb]
  apply ((h.sub g).const_mul (β/4)).congr
  intro t
  rw [raw]
  ring

theorem form (hc : IsCutoff c) (hb : 0 < β) (A : Tree.Links N) :
    pulse β c A = (signedForm c N A A - gaugeForm c N A A)/2 := by
  have h := Saddle.fermion_eq hc A
  simp only [Saddle.fermion,sub_apply] at h
  rw [exact hc hb]
  linarith

theorem zero (β : ℝ) (c : SU2 → ℝ) (A : Tree.Links N) :
    signedAt β c A 0 - wilsonAt β c A 0 = pulse β c A := by
  simp only [signedAt,wilsonAt,if_true,Fluctuation.shift,signedShift,pulse]
  ring

end ChargeLimit.HardStep
