import ChargeLimit.RadialScale

/-! A dimension-explicit exponential bound for the total rescaled free square. -/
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

def budget (β : ℝ) (u : Flat N) := area N ^ 2 + β * ∑ i, u i ^ 2

def far (β : ℝ) (u : Flat N) := Real.exp (budget β u / 2048 - 200 * area N^2)

lemma budget_floor (hb : 0 ≤ β) (u : Flat N) : area N ^ 2 ≤ budget β u :=
  le_add_of_nonneg_right (mul_nonneg hb (Finset.sum_nonneg fun _ _ => sq_nonneg _))

lemma budget_pos (hb : 0 ≤ β) (u : Flat N) : 0 < budget β u :=
  (sq_pos_of_pos (area_pos N)).trans_le (budget_floor hb u)

lemma budget_cont (β : ℝ) (N : ℕ+) : Continuous (budget (N:=N) β) := by
  unfold budget
  fun_prop

lemma far_regular (r β : ℝ) (N : ℕ+) : Regular r (far (N:=N) β) := fun _ _ =>
  ((((budget_cont β N).div_const _).sub continuous_const).rexp).continuousAt

lemma Region.far_bound (R : Region L r β) (hu : u ∈ domain _ r) :
    density (potential β) u * far β u ≤
      Real.exp (-(135 * area N^2)) * insideDensity r β ((1/2:ℝ) • u) := by
  rw [insideDensity,indicator_of_mem (half_domain R.pos hu),density,density,far,
    ← Real.exp_add,← Real.exp_add,Real.exp_le_exp,budget]
  linarith only [R.half (Brascamp.Mesh.radius R.pos hu),sq_nonneg (area N)]

theorem Region.radial (R : Region L r β) (N : ℕ+) :
    avg r β (far (N:=N) β) ≤ 1 := by
  have h := (R.halved N).const_mul (Real.exp (-(135 * area N^2)))
  have hn : ∀ᵐ u : Flat N, 0 ≤ Real.exp (-(135 * area N^2)) *
      insideDensity r β ((1/2:ℝ) • u) := by
    refine Eventually.of_forall fun u => mul_nonneg (Real.exp_pos _).le ?_
    exact indicator_nonneg (fun _ _ => (Real.exp_pos _).le) _
  have ht := (R.law N).positive R.pos
  rw [avg,mean,div_le_iff₀ ht,one_mul,moment]
  refine (setIntegral_mono_on ((far_regular r β N).weighted (R.law N) R.pos)
    h.integrableOn (measurable_domain _ _) (fun u hu => R.far_bound hu)).trans
      ((setIntegral_le_integral h hn).trans ?_)
  rw [integral_const_mul,half_scale,Real.exp_neg,← mul_assoc]
  exact mul_le_of_le_one_left ht.le ((inv_mul_le_iff₀ (Real.exp_pos _)).mpr
    (by rw [mul_one]; exact halving_cost N))

end ChargeLimit.BoxLaw
