import ChargeLimit.BoxSpace

/-! Packing the real coordinate array into link triples preserves the sup cube and its exact unit volume. -/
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
open Force (chord)
open Haar (Links law Edge)
open TreeHaar (fill Free)
variable {U : GaugeField (N*2)} {V : GaugeField N} {A : Tree.Links N}
  {G : Links (Free N)} {η : ℝ}

def unfoldLinks (N : ℕ+) : FreeHessian.U N →L[ℝ] Flat N :=
  LinearMap.toContinuousLinearMap {
    toFun U i := U i.1 i.2
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }

def arrange (N : ℕ+) : Flat N ≃L[ℝ] FreeHessian.U N :=
  LinearEquiv.toContinuousLinearEquiv {
    toLinearMap := pack N
    invFun := unfoldLinks N
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }

lemma pack_le (u : Flat N) : ‖pack N u‖ ≤ ‖u‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
  intro e
  exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun a => norm_le_pi_norm u (e,a)

lemma pack_norm (u : Flat N) : ‖pack N u‖ = ‖u‖ := by
  apply le_antisymm (pack_le u)
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => ?_
  exact (norm_le_pi_norm (pack N u i.1) i.2).trans (norm_le_pi_norm _ _)

lemma pack_back (N : ℕ+) (r : ℝ) :
    arrange N ⁻¹' closedBall 0 r = closedBall 0 r := by
  ext u
  simp only [mem_preimage,mem_closedBall,dist_zero_right]
  rw [show arrange N u = pack N u from rfl,pack_norm]

lemma unit_box {E J : Type} [Fintype J] [NormedAddCommGroup E] [MeasureSpace E] [SigmaFinite (volume : Measure E)]
    (he : volume (closedBall (0:E) (1/2)) = 1) :
    volume (closedBall (0:J → E) (1/2)) = 1 := by
  have heq : closedBall (0:J → E) (1/2) = univ.pi (fun _ => closedBall 0 (1/2)) := by
    ext u
    simp only [mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2),
      Set.mem_pi,mem_univ,true_implies]
  rw [heq,volume_pi_pi]
  simp only [he,Finset.prod_const_one]

lemma real_box : volume (closedBall (0:ℝ) (1/2)) = 1 := by
  rw [Real.closedBall_eq_Icc,Real.volume_Icc]
  norm_num

end ChargeLimit.BoxLaw
