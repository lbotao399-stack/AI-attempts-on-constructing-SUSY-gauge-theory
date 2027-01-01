import ChargeLimit.StressSquare
import ChargeLimit.StressVolume

/-! A second-moment bound for each coordinate of the derivative of the score. Schur orthogonality removes the beta squared term. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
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

def amplitude (q K M : ℝ) := 12 * 73728 * (M*(K/q))^2 + 32*K^2

lemma amplitude_nn (q K M : ℝ) : 0 ≤ amplitude q K M := by
  unfold amplitude
  positivity

lemma Region.grad_regular (R : Region L r β) (Y : Chart.Field N) (i : I N) :
    Regular r (fun u => (partialAt (score β Y) i u)^2) :=
  fun u hu => (Brascamp.Mesh.partial_cont i (R.score_smooth Y u hu)).pow 2

lemma square_estimate {u v A : ℝ} (h : |v| ≤ A) (β : ℝ) :
    |(β*u+v)^2| ≤ 2*β^2*u^2 + 2*A^2 := by
  have hh := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs] at hh
  rw [abs_of_nonneg (sq_nonneg _)]
  linarith only [hh,sq_nonneg (β*u-v)]

theorem Region.variance (R : Region L r β) (g : Core q K) (m : TileBound M)
    (o : Optimal Y) (hy : Damped q K x Y) (i : I N) :
    avg r β (fun u => (partialAt (score β Y) i u)^2) ≤
      β * amplitude q K M * (q ^ steps x (idx N i))^2 := by
  let d := q ^ steps x (idx N i)
  let D := deviation Y (Chart.unit (idx N i))
  have hf : Regular r (fun u => 2*β^2 * D u ^ 2) :=
    fun u hu => continuousAt_const.mul ((regular_deviation r _ _ u hu).pow 2)
  have hh := R.dominated (R.grad_regular Y i)
    (hf.add (g:=fun _ => 2*(4*K*d)^2) (fun _ _ => continuousAt_const)) (by
      intro u hu
      have ht := small L (R.bound hu)
      rw [R.partial_score hu,o.split ht]
      exact square_estimate (barrier_entry g ht hy i) β)
  rw [R.add hf (fun _ _ => continuousAt_const),R.const,avg_scale] at hh
  refine (le_abs_self _).trans (hh.trans ((add_le_add_left
    (mul_le_mul_of_nonneg_left (R.star_mean g m hy i) (show 0 ≤ 2*β^2 by positivity)) _).trans ?_))
  have hp := R.beta
  change 2*β^2 * (6 * (M*(K/q) * d)^2 * (73728/β)) + 2*(4*K*d)^2 ≤
    β * amplitude q K M * d^2
  rw [amplitude,show 2*β^2 * (6 * (M*(K/q)*d)^2 * (73728/β)) =
    β * (12*73728*(M*(K/q))^2) * d^2 by field_simp; ring]
  linarith only [mul_nonneg (sub_nonneg.mpr R.cold) (sq_nonneg (K*d))]

end ChargeLimit.BoxLaw
