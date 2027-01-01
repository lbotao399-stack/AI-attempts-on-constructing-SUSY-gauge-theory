import ChargeLimit.FlatCost.Series

/-! The slack contraction leaves room for a geometric series even for non-self-adjoint perturbations in the complex tube. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.FlatCost

open Matrix
open Propagator (Free Clean green flat)
open Schatten (hs)
open scoped NNReal
variable {N : ℕ+} {cut : Paper.Lattice N} {A B C D E F X Y : FieldOp N}
  {a b c d : ℝ} {r : ℝ≥0}
open YM.CF
attribute [local instance] YM.CF.opCStarAlgebra

def rate : ℝ := 2047/2048

lemma rate_pos : 0 < rate := by norm_num [rate]
lemma rate_lt : rate < 1 := by norm_num [rate]

structure Tube (A : FieldOp N) : Prop where
  bound : ‖A‖ ≤ 17
  good : ‖slack A‖ ≤ Tail.rate

lemma tube (h : Safe A) : Tube A :=
  ⟨h.bound.trans (by norm_num),h.good.trans Tail.rho_le⟩

lemma small (h : Budget cut r (A-B) (1/1024)) (hb : Free cut B)
    (ha : Tube A) (hd : Tube B) :
    Budget cut r (slack A - slack B) (1/2048) := by
  have hu := Budget.change hb hb h h ha.bound hd.bound hd.bound
  rw [slack,slack,sub_sub_sub_cancel_left,← smul_sub,sq,sq,← neg_sub,smul_neg,← neg_smul]
  exact (hu.real (-(1/256:ℝ))).mono (by norm_num)

theorem contract (h : Budget cut r (A-B) (1/1024)) (hb : Free cut B)
    (ha : Tube A) (hd : Tube B) :
    Cost cut r (slack A) (slack B) rate := by
  have hu : cap (slack A) (slack B) ≤ Tail.rate := max_le ha.good hd.good
  refine ⟨Relative.free_slack hb,(small h hb ha hd).mono ?_⟩
  unfold Tail.rate at hu
  unfold rate
  linarith only [hu]

end ChargeLimit.FlatCost
