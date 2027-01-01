import ChargeLimit.StressStar

/-! Squaring the local Wilson derivative costs the exact incidence count. -/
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

theorem Region.star (R : Region L r β) (g : Core q K) (m : TileBound M)
    (hy : Damped q K x Y) (hu : u ∈ closedBall 0 r) (i : I N) :
    deviation Y (Chart.unit (idx N i)) u ^ 2 ≤
      6 * (M*(K/q) * q ^ steps x (idx N i))^2 * neighborhood i u := by
  let G := fun f => localChange f (read f Y) (read f (Chart.unit (idx N i))) u
  have hh : (∑ f ∈ stars i, G f)^2 ≤ ((stars i).card:ℝ) * ∑ f ∈ stars i, (G f)^2 :=
    sq_sum_le_card_mul_sum_sq
  rw [FreeHessian.stars_six,Nat.cast_ofNat] at hh
  rw [star_sum,neighborhood,mul_assoc]
  refine hh.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun f hf => ?_
  rw [← sq_abs,← mul_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (local_bound g m hy (R.visible_small hu f) hf) _

lemma Region.star_mean (R : Region L r β) (g : Core q K) (m : TileBound M)
    (hy : Damped q K x Y) (i : I N) :
    avg r β (fun u => deviation Y (Chart.unit (idx N i)) u ^ 2) ≤
      6 * (M*(K/q) * q ^ steps x (idx N i))^2 * (73728/β) := by
  have hf : Regular r (fun u => deviation Y (Chart.unit (idx N i)) u ^ 2) :=
    fun u hu => (regular_deviation r _ _ u hu).pow 2
  have hg : Regular r (fun u => 6 * (M*(K/q) * q ^ steps x (idx N i))^2 * neighborhood i u) :=
    fun u hu => continuousAt_const.mul (neighborhood_reg r i u hu)
  have he := R.dominated hf hg fun u hu => by
    rw [abs_of_nonneg (sq_nonneg _)]
    exact R.star g m hy hu i
  rw [avg_scale] at he
  exact (le_abs_self _).trans (he.trans (mul_le_mul_of_nonneg_left (R.near i) (by positivity)))

end ChargeLimit.BoxLaw
