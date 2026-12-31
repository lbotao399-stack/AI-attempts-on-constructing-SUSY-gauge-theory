import ChargeLimit.BornKernel

/-! Every free reading used in the finite linear combination is
an absolutely convergent integral on a separated compact region. -/
noncomputable section
open Paper Matrix MeasureTheory Filter Set
open scoped Matrix.Norms.L2Operator ContDiff Topology
namespace ChargeLimit.Born
open Cube Tubes
variable {g : Test} {F : Field} {G : Space → Mat} {p : Space × Space}
variable {k l α b μ : Fin 4}
open LatticeWard (euclideanRows)
open Physical.Frames (block sum_fields)
open Physical (partialTest)

def pairValue (k l : Fin 4) (d : Paper.Field) (f g : Test) : ℂ :=
  ∫ p : Space × Space, f p.1 * g p.2 * freePair (sep p) k l d

lemma H_cont {x : Space} (h : x ≠ 0) (i k : Fin 4) :
    ContinuousAt (fun x => H x i k) x := by
  have hx := radius_ne h
  have hi := (coord_smooth i).continuous.continuousAt (x:=x)
  have hk := (coord_smooth k).continuous.continuousAt (x:=x)
  have hr := radius_smooth.continuous.continuousAt (x:=x)
  exact (continuousAt_const.sub
    (((continuousAt_const.mul hk).div hr hx).mul hi)).div
      (hr.pow 2) (pow_ne_zero _ hx)

lemma tensor_cont {x : Space} (h : x ≠ 0) (i j k l : Fin 4) :
    ContinuousAt (fun x => tensor x i j k l) x := by
  exact ((((H_cont h i k).mul continuousAt_const).sub
    ((H_cont h i l).mul continuousAt_const)).sub
    ((H_cont h j k).mul continuousAt_const)).add
    ((H_cont h j l).mul continuousAt_const)

lemma pair_cont {x : Space} (h : x ≠ 0) (k l : Fin 4) (d : Paper.Field) :
    ContinuousAt (fun x => freePair x k l d) x := by
  cases d with
  | bilinear _ => exact continuousAt_const
  | strength i j a =>
    simp only [pair_strength]
    exact (tensor_cont h i j k l).mul ((entry a 0).continuous.continuousAt.comp
      ((rad_smooth h 2).continuousAt.smul slash_smooth.continuous.continuousAt))

lemma pair_integrable (hg : Free.Probe g) (μ k l : Fin 4) (d : Paper.Field) :
    Integrable (fun p : Space × Space =>
      reflect g p.1 * partialTest g μ p.2 * freePair (sep p) k l d) := by
  simp_rw [← derivative_weight]
  refine integrable_piece hg ?_ ?_
  · intro p hp
    exact (((smooth_weight g).contDiffAt.continuousAt_fderiv (by simp)).clm_apply
      continuousAt_const).mul ((pair_cont (sep_ne hg hp) k l d).comp sep.continuous.continuousAt)
  intro p hp
  have hn : p ∉ tsupport (Free.weight g) := fun hu => hp (support_weight hg hu)
  rw [fderiv_of_notMem_tsupport ℝ hn]
  exact zero_mul _

end ChargeLimit.Born
