import ChargeLimit.JetTerms
import ChargeLimit.JetDamping

/-! Pass the pointwise remainder through the finite product Haar integral. -/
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

def integralTerm (E : Type) [Fintype E] (β : ℝ) (g : Links E → ℝ) :=
  scale E β * ∫ x, g x ∂law E

def partition (F Q : ℝ × Links E → ℝ) (β t : ℝ) := integralTerm E β (raw F Q β t)

lemma integrated {g h i j : Links E → ℝ} (hg : Integrable g (law E))
    (hh : Integrable h (law E)) (hi : Integrable i (law E)) (hj : Integrable j (law E))
    (he : ∀ x, |g x - h x - t*i x - t^2*j x| ≤ B * gaussian κ β x * |t|^3) :
    |integralTerm E β g - integralTerm E β h - t*integralTerm E β i -
      t^2*integralTerm E β j| ≤ B * integralTerm E β (gaussian κ β) * |t|^3 := by
  have hu : Integrable (gaussian κ β) (law E) :=
    integrable (continuous_const.mul (Gibbs.dist_cont 1)).rexp
  have hd : ‖∫ x, (g x - h x - t*i x - t^2*j x) ∂law E‖ ≤
      ∫ x, B * gaussian κ β x * |t|^3 ∂law E := by
    refine norm_integral_le_of_norm_le ((hu.const_mul _).mul_const _)
      (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs]
    exact he x
  have hs : Integrable (fun x => g x - h x) (law E) := hg.sub hh
  have hs' : Integrable (fun x => g x - h x - t*i x) (law E) := hs.sub (hi.const_mul _)
  rw [Real.norm_eq_abs,integral_sub hs' (hj.const_mul _),
    integral_sub hs (hi.const_mul _),integral_sub hg hh,integral_const_mul,
    integral_const_mul,integral_mul_const,integral_const_mul] at hd
  have hh' := mul_le_mul_of_nonneg_left hd (scale_nonneg E β)
  rw [← abs_of_nonneg (scale_nonneg E β),← abs_mul,abs_of_nonneg (scale_nonneg E β)] at hh'
  unfold integralTerm
  convert! hh' using 1
  · congr 1
    ring
  ring

end ChargeLimit.ThermalJet
