import ChargeLimit.HaarLaw

/-! An explicit integrable majorant over all independent real link coordinates. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Asymptotic

open Haar (Links law Edge)
open TreeHaar (Free fill)
open Force (chord)
open Chart.Coordinates (distance)
variable {E : Type} [Fintype E] {N : ℕ+} {β r R s κ : ℝ} {c : SU2 → ℝ}

open LocalHaar (Space put get)
open Chart (diag hessian)
variable {x : Links E} {u : Space E} {A q : Links E → ℝ} {a t M : ℝ}

def dim (E : Type) [Fintype E] := Module.finrank ℝ (Space E)

lemma dimension (E : Type) [Fintype E] : dim E = Fintype.card E * 3 := by
  simp [dim,LocalHaar.Space,Tree.Vec,Module.finrank_pi_fintype]

def size (u : Space E) := ∑ e, ∑ i, (u e i)^2

lemma size_nonneg (u : Space E) : 0 ≤ size u :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma scaling (u : Space E) (t : ℝ) : size (t • u) = t^2 * size u := by
  simp only [size,Pi.smul_apply,smul_eq_mul,mul_pow,Finset.mul_sum]

lemma gaussian (E : Type) [Fintype E] (ha : 0 < a) :
    Integrable (fun u : Space E => Real.exp (-a * size u)) := by
  have h : Integrable (fun v : Tree.Vec => ∏ i, Real.exp (-a * (v i)^2)) :=
    Integrable.fintype_prod (μ:=fun _ : Fin 3 => volume) (f:=fun _ (x : ℝ) => Real.exp (-a*x^2))
      (fun _ => integrable_exp_neg_mul_sq ha)
  simp only [size,Finset.mul_sum,Real.exp_sum]
  exact Integrable.fintype_prod (μ:=fun _ : E => volume)
    (f:=fun _ (v : Tree.Vec) => ∏ i, Real.exp (-a * (v i)^2)) fun _ => h

end ChargeLimit.Asymptotic
