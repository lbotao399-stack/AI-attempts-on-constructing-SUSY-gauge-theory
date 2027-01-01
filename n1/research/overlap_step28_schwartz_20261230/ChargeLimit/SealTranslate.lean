import ChargeLimit.SealChoice

/-! Exact translation of the wall inside a compact-support collar. No boundary derivative is discarded. -/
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

theorem Fit.translate (J : Fit η r) {g : Flat N → ℝ} (hz : ‖u‖ ≤ r/2)
    (hs : ∀ v ∈ closedBall 0 J.W.a, g v ≠ 0 → ‖v‖ ≤ r/2) :
    (∫ v in closedBall 0 J.W.a, g v) = ∫ v in closedBall 0 r, g (v+u) := by
  have he : (fun v : Flat N => v + u) ⁻¹' closedBall u r = closedBall 0 r := by
    ext v
    simp [dist_eq_norm]
  have ht := (measurePreserving_add_right volume u).setIntegral_preimage_emb
    (Homeomorph.addRight u).measurableEmbedding g (closedBall u r)
  rw [he] at ht
  rw [ht]
  have hu : closedBall u r ⊆ closedBall (0:Flat N) J.W.a := by
    intro v hv
    rw [mem_closedBall,dist_eq_norm] at hv
    rw [mem_closedBall,dist_zero_right]
    exact (norm_le_norm_sub_add v u).trans (by linarith only [hv,hz,J.twice,J.pos])
  apply setIntegral_eq_of_subset_of_ae_sdiff_eq_zero measurableSet_closedBall.nullMeasurableSet hu
  refine Eventually.of_forall fun v hv => ?_
  by_contra hh
  exact hv.2 (mem_closedBall.mpr (by
    rw [dist_eq_norm]
    exact (norm_sub_le _ _).trans (by linarith only [hs v hv.1 hh,hz])))

end ChargeLimit.BoxLaw
