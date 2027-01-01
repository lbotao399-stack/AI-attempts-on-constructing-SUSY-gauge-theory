import ChargeLimit.CouplingLog

/-! Physical formula for the signed coefficient and the ordinary nonzero-amplitude quotient. -/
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
variable {α : Type} {l : Filter α} {n : α → ℕ+} {b τ : α → ℝ} {R : ℝ}
open Saddle.Matching (balance_pos)
open Gibbs (m m_pos)
variable {P δ K W B : ℝ}

def schurCost (i j : Fin 4) (N : ℕ+) :=
  (Tree.effective (mode i j false N) + Tree.effective (mode i j true N)) / 16

def coefficient (β : ℝ) (c : SU2 → ℝ) (i j : Fin 4) (N : ℕ+) :=
  (Thermal.Vacuum.coefficient β c (Tree.lift (mode i j false N)) +
    Thermal.Vacuum.coefficient β c (Tree.lift (mode i j true N))) / 4

lemma original (β : ℝ) (c : SU2 → ℝ) (i j : Fin 4) (N : ℕ+) :
    measuredSigned β c i j N 0 =
      β * (coefficient β c i j N - schurCost i j N) / wilsonCost N := by
  simp only [measuredSigned,paired,signedAt,if_true,signedShift,coefficient,schurCost]
  ring

def excess (β : ℝ) (c : SU2 → ℝ) (A : Tree.Links N) (t : ℝ) :=
  (Thermal.Vacuum.cost β c (Tree.lift A t) - Optimum.minimum (Tree.lift A t)) / 4

lemma actual (β : ℝ) (c : SU2 → ℝ) (i j : Fin 4) (N : ℕ+) (ht : t ≠ 0) :
    measuredSigned β c i j N t =
      β * (excess β c (mode i j false N) t + excess β c (mode i j true N) t) /
        (t^2 * wilsonCost N) := by
  simp only [measuredSigned,paired,signedAt,if_neg ht,Fluctuation.signedRateShift,excess]
  rw [← div_div]
  ring

theorem coefficient_limit (hc : IsCutoff c) (e : i ≠ j) (hR : 0 < R)
    (hn : Tendsto (fun y => (n y).val) l atTop)
    (hb : ∀ᶠ y in l, (m (n y):ℝ)^18 ≤ R * b y) :
    Tendsto (fun y => b y * (coefficient (b y) c i j (n y) - schurCost i j (n y)) /
      (wilsonCost (n y) * Real.log (n y).val)) l (𝓝 (2/(3*Real.pi^2))) := by
  have hw : ∀ᶠ y in l, Regime R 0 (n y) (b y) 0 :=
    hb.mono fun _ h => ⟨h,by simp⟩
  apply (joint hc e hR le_rfl hn hw).2.congr
  intro y
  rw [original,div_div]

end ChargeLimit.HardStep
