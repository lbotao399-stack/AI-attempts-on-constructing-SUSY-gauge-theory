import ChargeLimit.JetFamily
import ChargeLimit.JetGaussian

/-! An actual centered compact integral and its first two Taylor coefficients. -/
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

structure Moving (F Q : ℝ × Links E → ℝ) (κ : ℝ) : Prop where
  phase : Regular F
  amp : Regular Q
  pos : 0 < κ
  center : ∀ᶠ t : ℝ in 𝓝 0, F (t,1) = 0
  gap : ∀ᶠ t : ℝ in 𝓝 0, ∀ x, κ * Gibbs.distSq x 1 ≤ F (t,x)

lemma Moving.stationary (h : Moving F Q κ) : Flat (chart F) := by
  apply station h.phase.smooth
  · simpa only [chart,LocalHaar.put_zero] using h.center
  filter_upwards [(continuous_fst.tendsto (0 : ℝ × LocalHaar.Space E)).eventually h.gap]
    with p hp
  exact (mul_nonneg h.pos.le (Gibbs.dist_nonneg (put p.2) 1)).trans (hp (put p.2))

def exponent (F : ℝ × Links E → ℝ) (β : ℝ) (x : Links E) (n : ℕ) (t : ℝ) :=
  -β * eval F x n t

def raw (F Q : ℝ × Links E → ℝ) (β t : ℝ) (x : Links E) := Q (t,x) * Real.exp (-β * F (t,x))

def oneTerm (F Q : ℝ × Links E → ℝ) (β : ℝ) (x : Links E) :=
  w1 (exponent F β x) (eval Q x) 0

def twoTerm (F Q : ℝ × Links E → ℝ) (β : ℝ) (x : Links E) :=
  w2 (exponent F β x) (eval Q x) 0 / 2

omit [Fintype E] in
lemma raw_eq (F Q : ℝ × Links E → ℝ) (β t : ℝ) (x : Links E) :
    raw F Q β t x = w0 (exponent F β x) (eval Q x) t := by
  simp only [w0,exponent,eval,jet_zero,raw]

end ChargeLimit.ThermalJet
