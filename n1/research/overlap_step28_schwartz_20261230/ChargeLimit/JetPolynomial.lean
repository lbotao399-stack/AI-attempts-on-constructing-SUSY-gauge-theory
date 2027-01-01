import ChargeLimit.JetWeight

/-! Control all third derivative terms, including the mixed amplitude and phase terms. -/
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

private lemma ad {a b c d : ℝ} (h : |a| ≤ c) (k : |b| ≤ d) : |a+b| ≤ c+d :=
  (abs_add_le _ _).trans (add_le_add h k)

private lemma mu {a b c d : ℝ} (h : |a| ≤ c) (k : |b| ≤ d) : |a*b| ≤ c*d := by
  rw [abs_mul]
  exact mul_le_mul h k (abs_nonneg _) ((abs_nonneg _).trans h)

lemma polynomial (hd : ∀ n, 1 ≤ n → n ≤ 3 → |d n t| ≤ B)
    (hq : ∀ n, n ≤ 3 → |q₀ n t| ≤ M) (hb : 1 ≤ B) :
    |w3 d q₀ t| ≤ 15*M*B^3 * Real.exp (d 0 t) := by
  have hu := hd 1 (by decide) (by decide)
  have hv := hd 2 (by decide) (by decide)
  have hw := hd 3 (by decide) (by decide)
  have hc : |(3:ℝ)| ≤ 3 := by norm_num
  have ha := hq 0 (by decide)
  have he := hq 1 (by decide)
  have hi := hq 2 (by decide)
  have hj := hq 3 (by decide)
  have hh := ad (ad (ad (ad (ad (ad hj (mu (mu hc hi) hu)) (mu (mu hc he) hv))
    (mu (mu hc he) (mu hu hu))) (mu ha hw)) (mu (mu (mu hc ha) hu) hv))
    (mu ha (mu (mu hu hu) hu))
  rw [w3,abs_mul,abs_of_pos (Real.exp_pos _),pow_succ (d 1 t) 2,pow_two]
  refine mul_le_mul_of_nonneg_right (hh.trans ?_) (Real.exp_pos _).le
  have hm := (abs_nonneg _).trans ha
  have h1 : M ≤ M*B := le_mul_of_one_le_right hm hb
  have h2 := mul_le_mul_of_nonneg_right h1 (zero_le_one.trans hb)
  have h3 := mul_le_mul_of_nonneg_right h2 (zero_le_one.trans hb)
  linarith only [h1,h2,h3]

end ChargeLimit.ThermalJet
