import ChargeLimit.BrickRate

/-! Exponential off-diagonal bound for the exact logarithmic Haar term. -/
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

def middle (N : ℕ+) : TreeHaar.Free N ↪ Index N where
  toFun := mid
  inj' := fun _ _ he => congrArg Prod.fst ((idx N).injective he)

theorem Rate.volume (h : Rate L p q) (g : Core q K) (hu : ‖X‖ ≤ 1)
    (hx : Damped q K x Y) (hy : Damped q K y Z) :
    |hessian barrier X Y Z| ≤ 4*K^2 * p ^ steps x y * LocalResponse.total p 0 := by
  have hp := h.pos
  have hk := g.scale
  have hq := g.pos
  rw [barrier_second hu]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left (LocalResponse.row hp.le h.lt x (middle N))
    (by positivity))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun e _ => ?_
  have he := sec_range (middle_bound hu e)
  rw [abs_mul,abs_mul,abs_of_pos he.1]
  refine (mul_le_mul (mul_le_mul he.2 (hx _) (abs_nonneg _) (by norm_num))
    (hy _) (abs_nonneg _) (by positivity)).trans ?_
  change _ ≤ _ * p ^ steps x (mid e)
  linarith only [mul_le_mul_of_nonneg_left (h.join hq x y (mid e)) (sq_nonneg K)]

lemma Region.barrier_regular (R : Region L r β) (Y Z : Chart.Field N) :
    Regular r (fun u => hessian barrier (embed N u) Y Z) := by
  intro u hu
  have hh := Chart.continuous_hessian (barrier_smooth (small L (R.bound hu)))
  exact ((hh.comp (embed N).continuous.continuousAt).clm_apply continuousAt_const).clm_apply
    continuousAt_const

end ChargeLimit.BoxLaw
