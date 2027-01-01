import ChargeLimit.RelativeSum
import ChargeLimit.TailPower

/-! A contraction for the noncommutative binomial series in a uniform complex neighborhood. -/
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

lemma Bound.real (h : Bound cut E a) (s : ℝ) : Bound cut (s • E) (|s| * a) := by
  simpa only [Complex.coe_smul,Complex.norm_real,Real.norm_eq_abs] using h.scale (s:ℂ)

lemma free_slack (hb : Free cut B) : Free cut (slack B) := by
  have h := (hb.mul hb).scale ((-(1/256:ℝ)):ℂ)
  rw [neg_smul,Complex.coe_smul,← sq] at h
  rw [slack,sub_eq_add_neg]
  exact (Free.one cut).add h

lemma slack_price (hb : Free cut B) (hs : Safe B)
    (h : Bound cut (A-B) (r.val/1024)) :
    Bound cut (slack A - slack B) (r.val/1024) := by
  have hr := r.property.1
  have hu := r.property.2
  have hj := Bound.change hb hb h h
  have hl : ‖B‖ + r.val/1024 ≤ 17 := by linarith only [hs.bound,hu]
  have hx := hj.mono (add_le_add (mul_le_mul_of_nonneg_right hl h.nonneg)
    (mul_le_mul_of_nonneg_left hs.bound h.nonneg))
  rw [slack,slack,sub_sub_sub_cancel_left,← smul_sub,sq,sq,← neg_sub,smul_neg,← neg_smul]
  apply (hx.real (-(1/256:ℝ))).mono
  rw [abs_neg,abs_of_pos (by norm_num)]
  linarith only [hr]

theorem contract (hb : Free cut B) (hs : Safe B)
    (h : Bound cut (A-B) (r.val/1024)) :
    Cost cut r (slack A) (slack B) Tail.rate := by
  refine ⟨free_slack hb,hs.good.trans Tail.rho_le,(slack_price hb hs h).mono ?_⟩
  rw [div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_left (by
    have h0 := hs.good
    unfold rho at h0
    unfold Tail.rate
    linarith only [h0]) r.property.1

end ChargeLimit.Relative
