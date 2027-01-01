import ChargeLimit.JetMoving
import ChargeLimit.JetAbsorb

/-! An integrable, temperature-scaled bound for the moving third derivative. -/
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

def gaussian (κ β : ℝ) (x : Links E) := Real.exp (-(κ*β) * Gibbs.distSq x 1)

lemma Moving.damping (h : Moving F Q κ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ t : ℝ in 𝓝 0, ∀ β, 0 < β → ∀ x,
      |w3 (exponent F β x) (eval Q x) t| ≤ C * gaussian (κ/2) β x := by
  obtain ⟨a,ha,hd⟩ := collect (F:=F) (u:=fun x => Gibbs.distSq x 1)
    (fun x => Gibbs.dist_nonneg x 1) (h.phase.global h.stationary)
  obtain ⟨M,hm,hq⟩ := h.amp.amplitude
  have hk := h.pos
  refine ⟨15*M*(1+a/(κ/6))^3,by positivity,?_⟩
  filter_upwards [h.gap,hd,hq] with t hg he hu
  intro β hb x
  have hl := mul_nonneg hb.le (Gibbs.dist_nonneg x 1)
  rw [gaussian,← neg_mul (κ/2) β,mul_assoc (-(κ/2))]
  apply absorb hk hm ha hl _ _ (hu x)
  · rw [exponent,eval,jet_zero,neg_mul]
    apply neg_le_neg
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hg x) hb.le
  intro n _ hn
  rw [exponent,abs_mul,abs_neg,abs_of_pos hb,mul_left_comm a]
  exact mul_le_mul_of_nonneg_left (he x n hn) hb.le

end ChargeLimit.ThermalJet
