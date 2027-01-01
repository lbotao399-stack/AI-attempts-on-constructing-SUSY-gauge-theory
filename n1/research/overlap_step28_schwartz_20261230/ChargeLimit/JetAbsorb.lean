import ChargeLimit.JetPolynomial

/-! Absorb three powers of the scaled distance at half the original decay. -/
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

lemma absorb {v₀ : ℝ} (hk : 0 < κ) (hm : 0 < M) (ha : 0 < a) (hl : 0 ≤ v₀)
    (hp : d 0 t ≤ -(κ*v₀))
    (hd : ∀ n, 1 ≤ n → n ≤ 3 → |d n t| ≤ a*v₀)
    (hq : ∀ n, n ≤ 3 → |q₀ n t| ≤ M) :
    |w3 d q₀ t| ≤ (15*M*(1+a/(κ/6))^3) * Real.exp (-(κ/2)*v₀) := by
  let v := κ/6*v₀
  have hv : 0 ≤ v := by unfold v; positivity
  have he := Real.add_one_le_exp v
  have h1 : 1 ≤ Real.exp v := by linarith
  have h2 : 1 ≤ 1+a/(κ/6) := le_add_of_nonneg_right (by positivity)
  have h3 : a*v₀ ≤ (1+a/(κ/6))*Real.exp v := by
    calc
      a*v₀ = a/(κ/6)*v := by unfold v; field_simp
      _ ≤ _ := mul_le_mul (le_add_of_nonneg_left zero_le_one) (by linarith) hv (by positivity)
  apply (polynomial (fun n hn hh => (hd n hn hh).trans h3) hq
    (one_le_mul_of_one_le_of_one_le h2 h1)).trans
  rw [mul_pow,← Real.exp_nat_mul]
  have hr : 3*v + d 0 t ≤ -(κ/2)*v₀ := by unfold v; linarith
  rw [← mul_assoc (15*M),mul_assoc (15*M*_),← Real.exp_add]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by simpa using hr)) (by positivity)

end ChargeLimit.ThermalJet
