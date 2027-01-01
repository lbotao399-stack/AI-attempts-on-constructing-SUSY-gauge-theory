import ChargeLimit.PulseRate

/-! Fourth powers with a small exponential weight, separated into the interior and exceptional contributions. -/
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

def fourthFactor (K : ℝ) := 1 + (8 / rate K)^4

lemma factor_one (K : ℝ) : 1 ≤ fourthFactor K :=
  le_add_of_nonneg_right (by positivity)

lemma fourthFactor_pos (K : ℝ) : 0 < fourthFactor K := one_pos.trans_le (factor_one K)

lemma fourth_inner {n x : ℝ} (hk : 0 < K) (hn : 0 < n) (hx : 0 ≤ x) :
    x^4 * Real.exp (rate K * x / n / 2) ≤
      fourthFactor K * n^4 * Real.exp (rate K * x / n) := by
  let y := rate K*x/n/8
  have hp := rate_pos hk
  have hl : y ≤ Real.exp y := by linarith only [Real.add_one_le_exp y]
  have he : x ≤ 8 / rate K * n * Real.exp y := by
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ 8 / rate K * n))
    unfold y
    field_simp
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx he 4) (Real.exp_pos _).le).trans ?_
  rw [mul_pow,mul_pow,mul_assoc,← Real.exp_nat_mul,← Real.exp_add,
    show (↑(4:ℕ):ℝ)*y + rate K*x/n/2 = rate K*x/n by unfold y; norm_num; ring]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one)
      (by positivity)) (Real.exp_pos _).le

lemma fourth_outer {n x y : ℝ} (hy : y ∈ Icc (0:ℝ) 1) :
    (n^2*y)^4 * Real.exp (x/2) ≤ n^4 * (Real.exp x + n^8*y) := by
  have he : Real.exp (x/2)^2 = Real.exp x := by
    rw [sq,← Real.exp_add,add_halves]
  have h : y^8 ≤ y := pow_le_of_le_one hy.1 hy.2 (by decide)
  have hh : (n^4*y^4)^2 ≤ n^8*y := by
    rw [mul_pow,← pow_mul,← pow_mul]
    exact mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ n^8)
  have hg : n^4*y^4 * Real.exp (x/2) ≤ Real.exp x + n^8*y := by
    linarith only [he,hh,sq_nonneg (n^4*y^4-Real.exp (x/2)),sq_nonneg (Real.exp (x/2)),
      sq_nonneg (n^4*y^4)]
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left hg (by positivity : 0 ≤ n^4))

end ChargeLimit.BoxLaw
