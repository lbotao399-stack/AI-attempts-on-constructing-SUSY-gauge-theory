import ChargeLimit.NeutralFitted

/-! Separate sufficient tests for the measured opposite pair,
the strength rows, and the relative first current coefficient. -/
noncomputable section
open Paper Filter Set
open scoped Topology SchwartzMap
namespace ChargeLimit.Neutral
open Ordered
variable {N : ℕ+} {a R δ : ℝ} {k n : ℕ}
open Separated (ward Slow smear radius SpaceGap series)
open Susceptibility (Window)

open Intrinsic LatticeWard
open Physical (TestFamily)
open Mixing (Runs ratio fitted fitted_ok Together Valid Factors RelativeSmall)
variable {P : Regulators} {B : TestFamily} {b : Runs} {G : ℕ → Cube.Normalizer}

open Separated (Probes Scales)

def Relative (P : Regulators) (G : ℕ → Cube.Normalizer) (b : Runs) :=
  ∀ α, Slow P fun n => ‖Cube.colS G α n‖ / Mixing.size (ratio G b α n)

theorem relative_of_scales (hs : Scales P G) (b : Runs) : Relative P G b := by
  intro α
  apply (hs α).mono
  · exact Eventually.of_forall fun n => div_nonneg (norm_nonneg _) (Mixing.positive _).le
  exact Eventually.of_forall fun n => div_le_self (norm_nonneg _) (Mixing.one _)

theorem slow_price (h : P.Scaling) (hr : Opposite P) :
    Slow P (fun n => Curvature.cost (P.N n) (P.β n) P.c) := by
  apply ((Slow.constant h 1).add hr).mono
    (Eventually.of_forall fun _ => (Curvature.cost_pos _ _ _).le)
  refine Eventually.of_forall fun n => ?_
  have hh : 1 ≤ 1 + ‖reading (P.N n) (P.β n) P.c‖ :=
    le_add_of_nonneg_right (norm_nonneg _)
  exact Real.sqrt_le_iff.mpr ⟨zero_le_one.trans hh,by nlinarith⟩

theorem joint (h : P.Scaling) (hr : Opposite P)
    (hl : Probes B P) (hs : Relative P G b) : Joint B P G b := by
  have hc := slow_price h hr
  intro p
  unfold share divisor
  simp only [Mixing.norm_size]
  exact (hc.mul (hl p)).mul (hs p.1.val)

end ChargeLimit.Neutral
