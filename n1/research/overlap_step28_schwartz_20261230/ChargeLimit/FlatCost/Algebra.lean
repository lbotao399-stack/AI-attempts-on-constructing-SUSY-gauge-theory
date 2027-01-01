import ChargeLimit.FlatCost.Cost

/-! Subadditivity and submultiplicativity with one and the same scale r throughout. -/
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

lemma Cost.pure (r : ℝ≥0) (h : Free cut B) : Cost cut r B B ‖B‖ := by
  refine ⟨h,?_⟩
  rw [cap,max_self,sub_self,sub_self]
  exact Budget.zero _ _

lemma Cost.one (cut : Paper.Lattice N) (r : ℝ≥0) : Cost cut r 1 1 1 :=
  (pure r (Free.one cut)).mono norm_one.le

lemma Cost.add (h : Cost cut r A B a) (k : Cost cut r C D b) :
    Cost cut r (A+C) (B+D) (a+b) := by
  refine ⟨h.free.add k.free,?_⟩
  rw [show A+C-(B+D) = (A-B)+(C-D) by abel]
  refine (h.delta.add k.delta).mono ?_
  linarith only [cap_sub A B C D]

lemma Cost.scale (h : Cost cut r A B a) (z : ℂ) :
    Cost cut r (z • A) (z • B) (‖z‖*a) := by
  refine ⟨h.free.scale z,?_⟩
  rw [← smul_sub,cap_scale,← mul_sub]
  exact h.delta.scale _

lemma Cost.real (h : Cost cut r A B a) (s : ℝ) :
    Cost cut r (s • A) (s • B) (|s| * a) := by
  simpa only [Complex.coe_smul,Complex.norm_real,Real.norm_eq_abs] using h.scale (s:ℂ)

theorem Cost.mul (h : Cost cut r A B a) (k : Cost cut r C D b) :
    Cost cut r (A*C) (B*D) (a*b) := by
  refine ⟨h.free.mul k.free,?_⟩
  have hu := Budget.change h.free k.free h.delta k.delta (actual A B) (base A B) (base C D)
  refine hu.mono ?_
  linarith only [cap_mul A B C D]

theorem Cost.pow (h : Cost cut r A B a) (m : ℕ) : Cost cut r (A^m) (B^m) (a^m) := by
  induction m with
  | zero => simpa using one cut r
  | succ m ih =>
    rw [pow_succ,pow_succ,pow_succ]
    exact ih.mul h

end ChargeLimit.FlatCost
