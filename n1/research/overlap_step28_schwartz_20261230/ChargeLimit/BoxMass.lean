import ChargeLimit.BoxSize

/-! Exact Gaussian dilation and its positive total mass in every finite dimension. -/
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

def power (E : Type) [Fintype E] (s : ℝ) := -(3/2 * (Fintype.card E:ℝ) * Real.log s)

lemma mass_factor (E : Type) [Fintype E] (hs : 0 < s) :
    ((Real.sqrt s)^dim E)⁻¹ = Real.exp (power E s) := by
  have hp := inv_pos.mpr (pow_pos (Real.sqrt_pos.mpr hs) (dim E))
  rw [← Real.exp_log hp,Real.log_inv,Real.log_pow,
    Real.log_sqrt hs.le,power,Asymptotic.dimension]
  congr 1
  push_cast
  ring

lemma mass (A : Links E → ℝ) (hs : 0 < s) :
    (∫ u, heat A s u) = Real.exp (power E s) * gaussianMass A := by
  have he : heat A s = fun u => normal A (Real.sqrt s • u) := by
    funext u
    change Real.exp (-(s * quad A u)) = Real.exp (-(quad A _))
    rw [homogeneity,Real.sq_sqrt hs.le]
  rw [he,Measure.integral_comp_smul_of_nonneg _ _ _ (hR:=Real.sqrt_nonneg s),smul_eq_mul,
    ← mass_factor E hs]
  rfl

lemma heat_integrable (P : Phase A) (hs : 0 < s) : Integrable (heat A s) := by
  by_contra hh
  have h := integral_undef hh
  rw [mass A hs] at h
  exact (mul_pos (Real.exp_pos _) P.integral_pos).ne' h

end ChargeLimit.Saddle
