import ChargeLimit.MarginResponse

/-! Exponential decay of the genuine finite-beta reference correction in the optimal directions. -/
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

def reference (r β : ℝ) (d e : Coarse N) :=
  hessian (freeEnergy (partition r β)) 0 (lift d) (lift e) -
    β * hessian wilson 0 (lift d) (lift e)

theorem exponential (L : Bounds c) :
    ∃ p C : ℝ, 0 < p ∧ p < 1 ∧ 0 < C ∧
      ∀ {r β : ℝ}, Region L r β → ∀ {N : ℕ+} (d e : Coarse N),
        |reference r β d e| ≤ C * p ^ steps (cross N d) (cross N e) := by
  obtain ⟨q,K,g⟩ := LocalResponse.exists_core
  obtain ⟨p,h⟩ := rate_exists L g.lt
  obtain ⟨M,m⟩ := tile_bound
  let C := correctionCap p q K M
  refine ⟨p,max 1 C,h.pos,h.lt,one_pos.trans_le (le_max_left _ _),?_⟩
  intro r β R N d e
  rw [reference,R.identity]
  exact (R.response h g m (optimal d) (optimal e) (g.pulse d) (g.pulse e)).trans
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg h.pos.le _))

theorem summable_rows (L : Bounds c) (k : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ {r β : ℝ}, Region L r β → ∀ {N : ℕ+} (d : Coarse N),
      ∑ e, (steps (cross N d) (cross N e):ℝ)^k * |reference r β d e| ≤ B := by
  obtain ⟨p,C,hp,ht,hC,h⟩ := exponential L
  refine ⟨max 1 (C * LocalResponse.total p k),one_pos.trans_le (le_max_left _ _),?_⟩
  intro r β R N d
  refine le_trans ?_ (le_max_right _ _)
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (LocalResponse.moments hp.le ht k (cross N d) (cross N)) hC.le)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun e _ => ?_
  exact (mul_le_mul_of_nonneg_left (h R d e) (by positivity)).trans_eq (by ring)

end ChargeLimit.BoxLaw
