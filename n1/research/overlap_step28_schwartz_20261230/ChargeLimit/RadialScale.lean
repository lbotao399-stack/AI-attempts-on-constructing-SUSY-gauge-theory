import ChargeLimit.RadialHalf

/-! The exact Jacobian of simultaneous halving and an integrable density majorant. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator
namespace ChargeLimit.BoxLaw

open Chart (Index Bounds hessian action here read slot line)
open FreeHessian (I idx)
open LocalResponse (steps Damped Core Coarse cross lift)
open Force (Face faces visits)
open Brascamp.Mesh (Lower Potential Regular Smooth mean covariance cost Centered)
variable {N : ℕ+} {c : SU2 → ℝ} {β r a b t s κ p q K M : ℝ}
variable {i j : I N} {x y z : Index N} {X Y Z : Chart.Field N} {f : Face N}
variable {u v w : Flat N} {W : Chart.Field N} {δ : ℝ}
variable {L : Bounds c} {F G : Flat N → ℝ} {C : ℝ}
open Chart (Box)
open FreeHessian (readL)
open Laplace.Probe (diff)
open FreeHessian (stars)
open Brascamp.Mesh (partialAt)
variable {d e : Coarse N}
variable {c' : SU2 → ℝ} {T : Setup c'} {η : ℝ}
open Brascamp.Mesh (domain density total moment)
open Laplace.Probe (turns Spins)
variable {P Q : Chart.Field N → ℝ}
open Laplace.Probe (Jet)
variable {B D : ℝ}
open Brascamp.Mesh (measurable_domain mean_mono mean_scale mean_const)

def area (N : ℕ+) := (N.val:ℝ)^2

lemma area_one (N : ℕ+) : 1 ≤ area N := by
  have h : (1:ℝ) ≤ N.val := by exact_mod_cast N.pos
  exact one_le_pow₀ h

lemma area_pos (N : ℕ+) : 0 < area N := one_pos.trans_le (area_one N)

lemma area_sq (N : ℕ+) : area N ^ 2 = (N.val:ℝ)^4 := by unfold area; ring

lemma half_domain (hr : 0 < r) (hu : u ∈ domain _ r) :
    (1/2:ℝ) • u ∈ domain _ r := by
  intro i hi
  obtain ⟨h₁,h₂⟩ := hu i hi
  simp only [Pi.smul_apply,smul_eq_mul,mem_Ico]
  constructor <;> linarith

def insideDensity (r β : ℝ) : Flat N → ℝ := (domain _ r).indicator (density (potential β))

lemma Region.halved (R : Region L r β) (N : ℕ+) :
    Integrable (fun u : Flat N => insideDensity r β ((1/2:ℝ) • u)) := by
  have h : Integrable (insideDensity (N:=N) r β) :=
    (integrable_indicator_iff (measurable_domain _ _)).2
      ((Brascamp.Mesh.fixed (R.law N).cont).integrable R.pos)
  exact h.comp_smul (by norm_num)

lemma half_scale (r β : ℝ) (N : ℕ+) :
    (∫ u : Flat N, insideDensity r β ((1/2:ℝ) • u)) =
      2 ^ Fintype.card (I N) * total r (potential (N:=N) β) := by
  rw [Measure.integral_comp_smul_of_nonneg _ _ _ (hR:=by norm_num),smul_eq_mul,
    Module.finrank_pi,← inv_pow,one_div,inv_inv,insideDensity,integral_indicator (measurable_domain _ _)]
  rfl

lemma halving_cost (N : ℕ+) :
    (2:ℝ)^Fintype.card (I N) ≤ Real.exp (135 * area N^2) := by
  rw [area_sq,← count,← mul_one (Fintype.card (I N):ℝ),Real.exp_nat_mul]
  exact pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp 1]) _

end ChargeLimit.BoxLaw
