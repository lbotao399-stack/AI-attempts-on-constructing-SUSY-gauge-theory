import ChargeLimit.JetGlobal
import ChargeLimit.JetWeight

/-! Finite collections of time derivatives on compact fibers. -/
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

def eval (F : ℝ × Links E → ℝ) (x : Links E) (n : ℕ) (t : ℝ) := jet F n (t,x)

lemma Regular.tower (h : Regular F) : ∀ᶠ t : ℝ in 𝓝 0, ∀ x, Tower (eval F x) t := by
  filter_upwards [h.der 0,h.der 1,h.der 2] with t a b c
  exact fun x => ⟨a x,b x,c x⟩

lemma Tower.mul (h : Tower d t) (a : ℝ) : Tower (fun n s => a*d n s) t :=
  ⟨h.a.const_mul a,h.b.const_mul a,h.c.const_mul a⟩

omit [Fintype E] in
lemma collect {u : Links E → ℝ} (hu : ∀ x, 0 ≤ u x)
    (h : ∀ n, ∃ M : ℝ, 0 < M ∧ ∀ᶠ t : ℝ in 𝓝 0, ∀ x, |jet F n (t,x)| ≤ M * u x) :
    ∃ M : ℝ, 0 < M ∧ ∀ᶠ t : ℝ in 𝓝 0, ∀ x n, n ≤ 3 → |eval F x n t| ≤ M * u x := by
  obtain ⟨a,ha,A⟩ := h 0
  obtain ⟨b,hb,B⟩ := h 1
  obtain ⟨c,hc,C⟩ := h 2
  obtain ⟨d,hd,D⟩ := h 3
  refine ⟨a+b+c+d,by positivity,?_⟩
  filter_upwards [A,B,C,D] with t h0 h1 h2 h3
  intro x n hn
  interval_cases n
  · exact (h0 x).trans (mul_le_mul_of_nonneg_right (by linarith) (hu x))
  · exact (h1 x).trans (mul_le_mul_of_nonneg_right (by linarith) (hu x))
  · exact (h2 x).trans (mul_le_mul_of_nonneg_right (by linarith) (hu x))
  · exact (h3 x).trans (mul_le_mul_of_nonneg_right (by linarith) (hu x))

lemma Regular.amplitude (h : Regular Q) :
    ∃ M : ℝ, 0 < M ∧ ∀ᶠ t : ℝ in 𝓝 0, ∀ x n, n ≤ 3 → |eval Q x n t| ≤ M := by
  simpa only [mul_one] using collect (F:=Q) (u:=fun _ => 1) (fun _ => zero_le_one)
    (by simpa only [mul_one] using h.bound)

end ChargeLimit.ThermalJet
