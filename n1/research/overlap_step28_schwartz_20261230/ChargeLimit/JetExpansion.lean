import ChargeLimit.JetIntegral
import ChargeLimit.JetRemainder

/-! Uniform third-order remainder for the scaled centered Haar integral. -/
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

def Expansion (Z : ℝ → ℝ → ℝ) : Prop :=
  ∃ M r : ℝ, 0 < M ∧ 0 < r ∧ ∀ᶠ β : ℝ in atTop, ∃ a b : ℝ, ∀ t : ℝ, |t| < r →
    |Z β t - Z β 0 - t*a - t^2*b| ≤ M * |t|^3

theorem Moving.expansion (h : Moving F Q κ) : Expansion (partition F Q) := by
  obtain ⟨C,hc,hc'⟩ := h.remainder
  obtain ⟨K,hk,hk'⟩ := scaled_upper E (half_pos h.pos)
  obtain ⟨r,hr,he⟩ := Metric.mem_nhds_iff.mp (h.base.and hc')
  refine ⟨C*K,r,mul_pos hc hk,hr,?_⟩
  filter_upwards [hk',eventually_gt_atTop (0:ℝ)] with β hb hp
  refine ⟨integralTerm E β (oneTerm F Q β),integralTerm E β (twoTerm F Q β),?_⟩
  intro t ht
  obtain ⟨ha,hd⟩ := he (show t ∈ ball (0:ℝ) r by simpa [Real.dist_eq])
  obtain ⟨hi,hj⟩ := h.terms β
  apply (integrated (ha β) (h.base.self_of_nhds β) hi hj (hd β hp)).trans
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb hc.le) (by positivity)

end ChargeLimit.ThermalJet
