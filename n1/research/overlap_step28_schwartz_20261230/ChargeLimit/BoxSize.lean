import ChargeLimit.BoxWindow

/-! Sup norm, Euclidean mass, and the radial form of the quadratic comparison law. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Saddle

open Haar (Links law Edge)
open TreeHaar (Free fill)
open Force (chord)
open Chart.Coordinates (distance)
variable {E : Type} [Fintype E] {N : ℕ+} {β r R s κ : ℝ} {c : SU2 → ℝ}

open LocalHaar (Space put get)
open Chart (diag hessian)
variable {x : Links E} {u : Space E} {A q : Links E → ℝ} {a t M : ℝ}

open Asymptotic (Phase form cost increment gaussianMass dim normal)
variable {v : Space E} {δ ρ K B L : ℝ}

open Asymptotic (Window)
variable {C : Constants} {G : Geometry} {D : Window E}

lemma size_lower (u : Space E) : ‖u‖^2 ≤ Asymptotic.size u := by
  apply (Real.le_sqrt (norm_nonneg _) (Asymptotic.size_nonneg u)).mp
  refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun i => ?_
  apply (Real.le_sqrt (norm_nonneg _) (Asymptotic.size_nonneg u)).mpr
  exact (Chart.Coordinates.vector_sq (u i)).trans (Finset.single_le_sum
    (f:=fun e => ∑ j, (u e j)^2) (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
    (Finset.mem_univ i))

lemma size_upper (hu : ‖u‖ ≤ ρ) : Asymptotic.size u ≤ 3 * (Fintype.card E:ℝ) * ρ^2 := by
  have he (i : E) (a : Fin 3) : (u i a)^2 ≤ ρ^2 := by
    rw [← sq_abs,← Real.norm_eq_abs]
    exact pow_le_pow_left₀ (norm_nonneg _)
      ((norm_le_pi_norm _ _).trans ((norm_le_pi_norm _ _).trans hu)) _
  refine (Finset.sum_le_sum (s:=Finset.univ) fun i _ =>
    Finset.sum_le_sum (s:=Finset.univ) fun j _ => he i j).trans ?_
  rw [Finset.sum_const,Finset.card_univ,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul,nsmul_eq_mul]
  push_cast
  exact le_of_eq (by ring)

def quad (A : Links E → ℝ) (u : Space E) := form A u / 2
def heat (A : Links E → ℝ) (s : ℝ) (u : Space E) := Real.exp (-(s * quad A u))

lemma homogeneity (A : Links E → ℝ) (u : Space E) (t : ℝ) :
    quad A (t • u) = t^2 * quad A u := by
  simp only [quad,Asymptotic.form,diag,map_smul,smul_apply,smul_eq_mul]
  ring

end ChargeLimit.Saddle
