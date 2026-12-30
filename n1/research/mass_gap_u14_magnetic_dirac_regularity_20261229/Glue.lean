import Regularity.LocalRead

/-!
# An everywhere smooth twisted representative of each weak solution
-/
noncomputable section
namespace XuGap.MagneticGrid.Regularity
open scoped InnerProductSpace BigOperators ContDiff
set_option maxHeartbeats 700000
set_option maxRecDepth 5000
set_option synthInstance.maxHeartbeats 180000
open Filter Topology MeasureTheory
open Matrix
open scoped Matrix.L2OpNorm ComplexConjugate
open XuGap.NativePTransitions947
open XuGap.MagneticMixedDerivatives947 (e)
open XuGap.MagneticSpin947 (Spin)
open XuGap.ActualFiniteSU2OverlapU01 (gammaSpin SU2 fundamental colorBasis)
open UnitAddTorus
open XuGap.NativePTransitions947 (Vec Shift)
open XuGap.MagneticMixedDerivatives947 (e)
open XuGap.NativeGridCells947 (unitMeasure unitCell unitMeasure_probability)


def reconstructed (X : Vec → Fiber) (x : Vec) := localRead X x x

variable {ε : ℝ} {X v : Vec → Fiber}

theorem Weak.pointwise (h : Weak ε X) (p : Test v) (x : Vec) :
    ⟪reconstructed X x,v x⟫_ℂ = reading X v x :=
  h.local_pair p (by rw [dist_self]; norm_num)

theorem Weak.glue (h : Weak ε X) {x a : Vec} (d : dist x a < 1/8) :
    reconstructed X x = localRead X a x := by
  apply ext_test x
  intro v p
  exact (h.pointwise p x).trans (h.local_pair p d).symm

theorem Weak.smooth (h : Weak ε X) : ContDiff ℝ ∞ (reconstructed X) := by
  apply contDiff_iff_contDiffAt.mpr
  intro a
  refine (h.smooth_local a).contDiffAt.congr_of_eventuallyEq ?_
  filter_upwards [Metric.ball_mem_nhds a (by norm_num : (0:ℝ)<1/8)] with x d
  exact h.glue d

theorem Weak.test (h : Weak ε X) : Test (reconstructed X) := by
  refine ⟨h.smooth,?_⟩
  intro x i
  apply ext_test (x+e i)
  intro v p
  rw [h.pointwise p,p.seam,(fiberAct _).inner_map_map,h.pointwise p,reading_period]

theorem Weak.agree (h : Weak ε X) : reconstructed X =ᵐ[unitMeasure] X := by
  obtain ⟨s,b,z⟩ := TopologicalSpace.exists_countable_dense Vec
  letI : Countable s := b.to_subtype
  have r (a : s) : ∀ᵐ x ∂unitMeasure, ∀ j,
      ⟪X x,strand a.val j x⟫_ℂ = reading X (strand a.val j) x :=
    ae_all_iff.mpr (fun j => (h.represents (strand_test a.val j)).symm)
  filter_upwards [ae_all_iff.mpr r] with x q
  obtain ⟨a,d,m⟩ := Metric.dense_iff.mp z x (1/8) (by norm_num)
  have t : dist x a < 1/8 := by rw [dist_comm]; exact d
  exact (h.glue t).trans (local_value t _ (q ⟨a,m⟩))

theorem Weak.transfer (h : Weak ε X) :
    Weak ε (reconstructed X) := by
  refine ⟨h.mem.ae_eq h.agree.symm,fun v p => ?_⟩
  refine Eq.trans (integral_congr_ae ?_) (h.annihilate v p)
  filter_upwards [h.agree] with x e
  rw [e]

#print axioms XuGap.MagneticGrid.Regularity.reconstructed
#print axioms XuGap.MagneticGrid.Regularity.Weak.pointwise
#print axioms XuGap.MagneticGrid.Regularity.Weak.glue
#print axioms XuGap.MagneticGrid.Regularity.Weak.smooth
#print axioms XuGap.MagneticGrid.Regularity.Weak.test
#print axioms XuGap.MagneticGrid.Regularity.Weak.agree
#print axioms XuGap.MagneticGrid.Regularity.Weak.transfer

end XuGap.MagneticGrid.Regularity
