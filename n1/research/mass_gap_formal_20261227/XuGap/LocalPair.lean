import XuGap.RemoteDerivative
import XuGap.MeasureOrbit

/-!
# From spacelike measurements to the two local Ward conditions

The two translated supports have radius 2r. Increase both radii
to 4r to allow a neighborhood of zero in every ordinary
translation direction. The separation constant is universal.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
variable {H ι L : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [Group L] [TopologicalSpace L] {S : JointSpectrum H}
  (X : ContinuumSector S L ι)

open Metric
variable {r K : ℝ} (hr : 0 < r) (A : LocalReading X.fields.susy X.fields.grade r K)
  (h : EvenAt X.fields (closedBall 0 (2*r)) A.op)
  (l : OperatorLocality X.fields) (w : WardLocality X.fields)

include h in
theorem ContinuumSector.read_local (x : Momentum) :
    EvenAt X.fields (closedBall x (2*r)) (X.readAt A x).op := by
  rw [← shift_ball]
  exact X.even_shift x h

include hr h l w in
theorem ContinuumSector.remote_pair (z : ℂ) {x y : Momentum}
    (hd : apart (closedBall x (4*r)) (closedBall y (4*r))) :
    WardPair (X.readAt A x) (X.readAt A y) z := by
  have he : 2*r ≤ 4*r := by linarith
  have hx := (X.read_local A h x).mono (closedBall_subset_closedBall he)
  have hy := (X.read_local A h y).mono (closedBall_subset_closedBall he)
  refine ⟨⟨_,hy.observed,l.generators w hd hx (X.readAt A x).agrees z⟩,?_⟩
  apply X.local_momentum
  intro j
  have ht : ∀ᶠ t : ℝ in 𝓝 0, 2*r + ‖t • axis j‖ < 4*r := by
    refine (show Continuous (fun t : ℝ => 2*r + ‖t • axis j‖) by fun_prop).continuousAt
      |>.eventually (gt_mem_nhds ?_)
    simp only [zero_smul,norm_zero,add_zero]
    linarith
  filter_upwards [ht] with t ht
  exact l.commute hd ((X.even_shift _ (X.read_local A h x)).mono (enlarge_ball ht.le))
    hy.observed

def ContinuumSector.readings (h : EvenAt X.fields (closedBall 0 (2*r)) A.op)
    (l : OperatorLocality X.fields) (w : WardLocality X.fields) (x : Momentum) :
    ReadingFamily X.fields.susy X.fields.grade r 24 K where
  read y := X.readAt A (r • (x + spaceVector y))
  localWard z _ _ hv := X.remote_pair hr A h l w z (apart_translates hr x hv)
  strong z u := (X.variation_cont A z u).comp
    (continuous_const.smul (continuous_const.add spaceVector.continuous))

#print axioms XuGap.ContinuumSector.read_local
#print axioms XuGap.ContinuumSector.remote_pair

end XuGap
