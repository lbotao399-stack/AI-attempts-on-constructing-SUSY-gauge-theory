import ChargeLimit.ToneStep

/-! Secants and true Taylor coefficients on the integrated signed and Wilson experiments. -/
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

def measuredGauge (β : ℝ) (c : SU2 → ℝ) (i j : Fin 4) (N : ℕ+) (t : ℝ) :=
  paired i j N (fun A => wilsonAt β c A t)

def measuredSigned (β : ℝ) (c : SU2 → ℝ) (i j : Fin 4) (N : ℕ+) (t : ℝ) :=
  paired i j N (fun A => signedAt β c A t)

lemma difference (β : ℝ) (c : SU2 → ℝ) (i j : Fin 4) (N : ℕ+) (t : ℝ) :
    measuredSigned β c i j N t - measuredGauge β c i j N t = experiment β c i j N t := by
  simp only [measuredSigned,measuredGauge,experiment,readout,paired]
  ring

def budget (N : ℕ+) (β t : ℝ) :=
  (N.val:ℝ)^2 * Saddle.Matching.balance N β + |t| * (N.val:ℝ)^4

lemma pairing (n : 4 ≤ N.val) (hb : 1 ≤ β) (hp : 0 ≤ P)
    {f g : Tree.Links N → ℝ} (h : ∀ s, let X := mode i j s N
      |f X - g X| ≤ P * (Saddle.Matching.balance N β + |t| * ComplexLink.length X) * Forest.mass X) :
    |paired i j N f - paired i j N g| ≤ P * budget N β t := by
  have hu := balance_pos N hb
  let u := P * (Saddle.Matching.balance N β + |t| * (N.val:ℝ)^2)
  have hs (s : Bool) : |f (mode i j s N) - g (mode i j s N)| ≤ u * Forest.mass (mode i j s N) := by
    refine (h s).trans (mul_le_mul_of_nonneg_right ?_ ?_)
    · unfold u
      gcongr
      exact size i j s N
    rw [← length_sq]
    positivity
  have hc := Screening.cost_pos (N:=N) (by omega)
  rw [paired,paired,← sub_div,abs_div,abs_of_pos hc,div_le_iff₀ hc,add_sub_add_comm]
  refine (abs_add_le _ _).trans ((add_le_add (hs false) (hs true)).trans ?_)
  rw [← mul_add,sum_sq]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (cost_lower n) (show 0 ≤ P * budget N β t from
    by unfold budget; positivity))
  unfold u budget
  exact le_of_eq (by ring)

end ChargeLimit.HardStep
