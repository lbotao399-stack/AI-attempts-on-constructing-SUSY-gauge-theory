import ChargeLimit.PulseSplit

/-! A volume-independent Laplace parameter chosen before the coupling and the torus. -/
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

def rate (K : ℝ) := min (1/5000000000) (1/(5000000000*K))

lemma rate_pos (hk : 0 < K) : 0 < rate K := by unfold rate; positivity

lemma rate_small (K : ℝ) : rate K ≤ 1/16384 :=
  le_trans (min_le_left _ _) (by norm_num)

lemma rate_one (K : ℝ) : rate K ≤ 1 := le_trans (rate_small K) (by norm_num)

lemma rate_mul (hk : 0 < K) : rate K * K ≤ 1/5000000000 := by
  refine (mul_le_mul_of_nonneg_right (min_le_right _ _) hk.le).trans_eq ?_
  field_simp

lemma rate_cost (hk : 0 < K) (hb : 0 < β) :
    2000000*K*β*rate K^2 ≤ β/2048 := by
  have h := (mul_le_mul_of_nonneg_right (rate_mul hk) (rate_pos hk).le).trans
    (mul_le_mul_of_nonneg_left (rate_one K) (by norm_num))
  linarith only [mul_le_mul_of_nonneg_left h hb.le,hb]

lemma rate_location (hk : 0 < K) (N : ℕ+) :
    0 ≤ rate K / area N ∧ rate K / area N * K ≤ 1/16384 := by
  exact ⟨(div_pos (rate_pos hk) (area_pos N)).le,
    (mul_le_mul_of_nonneg_right (div_le_self (rate_pos hk).le (area_one N)) hk.le).trans
      ((rate_mul hk).trans (by norm_num))⟩

end ChargeLimit.BoxLaw
