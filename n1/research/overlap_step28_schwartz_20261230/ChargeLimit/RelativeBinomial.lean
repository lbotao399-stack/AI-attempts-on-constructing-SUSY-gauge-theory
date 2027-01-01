import ChargeLimit.RelativeSlack

/-! A convergent perturbation estimate on the complete inverse square root series. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Relative

open Matrix
open Propagator (Free Clean green flat)
open Schatten (hs)
variable {N : ℕ+} {cut : Lattice N} {A B C D E F X Y : FieldOp N} {a b c : ℝ}

variable {r : Icc (0:ℝ) 1}

open YM.CF
attribute [local instance] YM.CF.opCStarAlgebra

lemma term (h : Cost cut r (slack A) (slack B) Tail.rate) (k : ℕ) :
    Cost cut r (rsTerm A k) (rsTerm B k) (Tail.rate^k) := by
  refine ((h.pow k).real (SignScalar.c k)).mono ?_
  exact mul_le_of_le_one_left (pow_nonneg Tail.rate_pos.le _)
    (by simpa only [Real.norm_eq_abs] using SignScalar.c_norm k)

theorem inverse_root (h : Cost cut r (slack A) (slack B) Tail.rate) :
    Cost cut r (rsEval A) (rsEval B) 1024 := by
  have hg : HasSum (fun k : ℕ => Tail.rate^k) (1024:ℝ) := by
    have hs := hasSum_geometric_of_lt_one Tail.rate_pos.le Tail.rate_lt
    rwa [show (1-Tail.rate)⁻¹ = 1024 by norm_num [Tail.rate]] at hs
  exact Cost.series (term h) (rs_sum (h.actual.trans_lt Tail.rate_lt))
    (rs_sum (h.norm.trans_lt Tail.rate_lt)) hg

theorem sign (hb : Free cut B) (hs : Safe B)
    (h : Bound cut (A-B) (r.val/1024)) :
    Cost cut r (polarity A) (polarity B) 1088 := by
  have hx : Cost cut r A B 17 := by
    refine ⟨hb,hs.bound.trans (by norm_num),h.mono ?_⟩
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (by linarith only [hs.bound]) r.property.1
  exact ((hx.real (1/16:ℝ)).mul (inverse_root (contract hb hs h))).mono (by norm_num)

end ChargeLimit.Relative
