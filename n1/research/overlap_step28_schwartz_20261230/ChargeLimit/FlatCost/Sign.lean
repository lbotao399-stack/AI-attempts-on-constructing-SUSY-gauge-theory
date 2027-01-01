import ChargeLimit.FlatCost.Tube

/-! A relative estimate through the complete binomial series with a uniform gap and no restriction on the total perturbation. -/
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

lemma term (h : Cost cut r (slack A) (slack B) rate) (k : ℕ) :
    Cost cut r (rsTerm A k) (rsTerm B k) (rate^k) := by
  refine ((h.pow k).real (SignScalar.c k)).mono ?_
  exact mul_le_of_le_one_left (pow_nonneg rate_pos.le _)
    (by simpa only [Real.norm_eq_abs] using SignScalar.c_norm k)

theorem inverse_root (h : Cost cut r (slack A) (slack B) rate) :
    Cost cut r (rsEval A) (rsEval B) 2048 := by
  have hg : HasSum (fun k : ℕ => rate^k) (2048:ℝ) := by
    have hs := hasSum_geometric_of_lt_one rate_pos.le rate_lt
    rwa [show (1-rate)⁻¹ = 2048 by norm_num [rate]] at hs
  exact Cost.series (term h) (rs_sum (h.left.trans_lt rate_lt))
    (rs_sum (h.right.trans_lt rate_lt)) hg

theorem sign (h : Budget cut r (A-B) (1/1024)) (hb : Free cut B)
    (ha : Tube A) (hd : Tube B) :
    Cost cut r (polarity A) (polarity B) 2304 := by
  have hu : cap A B ≤ 17 := max_le ha.bound hd.bound
  have hx : Cost cut r A B 18 := ⟨hb,h.mono (by linarith only [hu])⟩
  exact ((hx.real (1/16:ℝ)).mul (inverse_root (contract h hb ha hd))).mono (by norm_num)

end ChargeLimit.FlatCost
