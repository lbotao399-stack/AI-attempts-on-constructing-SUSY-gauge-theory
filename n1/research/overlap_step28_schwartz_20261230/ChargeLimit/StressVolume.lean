import ChargeLimit.StressScore

/-! Only the middle angle on the specified free link contributes to the Haar derivative. -/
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

lemma barrier_entry (g : Core q K) (hx : ‖X‖ ≤ 1) (hy : Damped q K y Y) (i : I N) :
    |hessian barrier X Y (Chart.unit (idx N i))| ≤ 4*K*q^steps y (idx N i) := by
  have hk := g.scale
  have hq := g.pos
  rw [barrier_second hx,Finset.sum_eq_single i.1]
  · rw [Chart.unit]
    split
    · next he =>
      rw [mul_one,he,abs_mul,abs_of_pos (sec_range (middle_bound hx _)).1]
      exact (mul_le_mul (sec_range (middle_bound hx _)).2 (hy _) (abs_nonneg _) (by norm_num)).trans_eq
        (by ring)
    rw [mul_zero,abs_zero]
    positivity
  · intro e _ he
    have hn : idx N i ≠ mid e := fun hh => he (congrArg Prod.fst ((idx N).injective hh.symm))
    rw [Chart.unit,if_neg hn,mul_zero]
  simp

lemma Optimal.split (o : Optimal Y) (hu : ‖embed N u‖ ≤ 1) (β : ℝ) (i : I N) :
    stiffness β Y (Chart.unit (idx N i)) u =
      β * deviation Y (Chart.unit (idx N i)) u +
        hessian barrier (embed N u) Y (Chart.unit (idx N i)) := by
  rw [stiffness,energy_hess hu,deviation,o _ (FreeHessian.unit_free i),sub_zero]

end ChargeLimit.BoxLaw
