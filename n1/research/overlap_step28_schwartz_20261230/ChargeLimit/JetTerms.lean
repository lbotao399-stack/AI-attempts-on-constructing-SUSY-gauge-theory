import ChargeLimit.JetMoving

/-! Integrability of the centered family and Taylor coefficients at the trivial background. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.ThermalJet

open Haar (Links law Edge)
open TreeHaar (Free fill)
open Force (chord)
open Chart.Coordinates (distance)
variable {E : Type} [Fintype E] {N : ℕ+} {β r R s κ : ℝ} {c : SU2 → ℝ}

open LocalHaar (Space put get)
open Chart (diag hessian)
variable {x : Links E} {u : Space E} {A q : Links E → ℝ} {a t M : ℝ}

open scoped ContDiff
open Chart (line first second hessian)
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {f : ℝ × X → ℝ} {p : ℝ × X} {n : ℕ}

open LocalHaar (Env entry)
open Asymptotic (size dim)
variable {F Q : ℝ × Links E → ℝ}

variable {d q₀ : ℕ → ℝ → ℝ} {B : ℝ}

lemma integrable {g : Links E → ℝ} (h : Continuous g) : Integrable g (law E) :=
  h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

lemma Moving.base (h : Moving F Q κ) :
    ∀ᶠ t : ℝ in 𝓝 0, ∀ β, Integrable (raw F Q β t) (law E) := by
  filter_upwards [h.phase.slice,h.amp.slice] with t hf hq
  intro β
  exact integrable (hq.mul (continuous_const.mul hf).rexp)

lemma Moving.terms (h : Moving F Q κ) (β : ℝ) :
    Integrable (oneTerm F Q β) (law E) ∧ Integrable (twoTerm F Q β) (law E) := by
  have hd (n : ℕ) : Continuous (fun x => exponent F β x n 0) :=
    continuous_const.mul (h.phase.cont n)
  have hq (n : ℕ) : Continuous (fun x => eval Q x n 0) := h.amp.cont n
  constructor
  · exact integrable (((hq 1).add ((hq 0).mul (hd 1))).mul (hd 0).rexp)
  apply integrable
  exact (((((hq 2).add ((continuous_const.mul (hq 1)).mul (hd 1))).add
    ((hq 0).mul (hd 2))).add ((hq 0).mul ((hd 1).pow 2))).mul (hd 0).rexp).div_const _

end ChargeLimit.ThermalJet
