import ChargeLimit.GaussDet

/-! Compute the independent one-dimensional Gaussian factors with standard coordinate volume. -/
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

namespace Gaussian
open Module LinearMap.BilinForm
open LocalHaar (Space)

variable {T : Space E ≃ₗ[ℝ] Space E}

def standard (E : Type) [Fintype E] := (Real.sqrt (2*Real.pi))^dim E

lemma standard_pos (E : Type) [Fintype E] : 0 < standard E := by unfold standard; positivity

lemma triple :
    (∫ v : Tree.Vec, ∏ i, Real.exp (-(1/2:ℝ) * (v i)^2)) =
      (Real.sqrt (2*Real.pi))^3 := by
  rw [volume_pi,integral_fintype_prod_eq_prod
    (E:=fun _ : Fin 3 => ℝ) (fun _ x => Real.exp (-(1/2:ℝ) * x^2))]
  simp only [integral_gaussian,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  rw [show Real.pi / (1/2) = 2*Real.pi by ring]

theorem standard_mass (E : Type) [Fintype E] :
    (∫ u : Space E, Real.exp (-(size u / 2))) = standard E := by
  have he (u : Space E) : Real.exp (-(size u / 2)) =
      ∏ e, ∏ i, Real.exp (-(1/2:ℝ) * (u e i)^2) := by
    rw [show -(size u / 2) = -(1/2:ℝ) * size u by ring]
    simp only [size,Finset.mul_sum,Real.exp_sum]
  simp_rw [he]
  rw [volume_pi,integral_fintype_prod_eq_prod (E:=fun _ : E => Tree.Vec)
    (fun _ v => ∏ i, Real.exp (-(1/2:ℝ) * (v i)^2))]
  simp only [triple,Finset.prod_const,Finset.card_univ,standard,dimension,← pow_mul,Nat.mul_comm 3]

end Gaussian

end ChargeLimit.Asymptotic
