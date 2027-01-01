import ChargeLimit.RelativeProduct

/-! Submultiplicative estimates with reserve r for the perturbation, from zero to one. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Relative

open Matrix
open Propagator (Free Clean green flat)
open Schatten (hs)
variable {N : ℕ+} {cut : Lattice N} {A B C D E F X Y : FieldOp N} {a b c : ℝ}

variable {r : Icc (0:ℝ) 1}

structure Cost (cut : Lattice N) (r : Icc (0:ℝ) 1) (A B : FieldOp N) (a : ℝ) : Prop where
  base : Free cut B
  norm : ‖B‖ ≤ a
  change : Bound cut (A - B) (r.val * (a - ‖B‖))

lemma Cost.free (r : Icc (0:ℝ) 1) (h : Free cut B) : Cost cut r B B ‖B‖ := by
  refine ⟨h,le_rfl,?_⟩
  rw [sub_self,sub_self,mul_zero]
  exact Bound.zero _

lemma Cost.nonneg (h : Cost cut r A B a) : 0 ≤ a := (norm_nonneg _).trans h.norm

lemma Cost.slack (h : Cost cut r A B a) : ‖B‖ + r.val*(a-‖B‖) ≤ a := by
  exact add_le_of_le_sub_left
    (mul_le_of_le_one_left (sub_nonneg.mpr h.norm) r.property.2)

lemma Cost.actual (h : Cost cut r A B a) : ‖A‖ ≤ a := by
  refine (norm_le_norm_sub_add A B).trans ?_
  rw [add_comm]
  exact (add_le_add le_rfl h.change.op).trans h.slack

lemma Cost.mono (h : Cost cut r A B a) (he : a ≤ b) : Cost cut r A B b :=
  ⟨h.base,h.norm.trans he,h.change.mono (mul_le_mul_of_nonneg_left (sub_le_sub_right he _)
    r.property.1)⟩

lemma Cost.one (cut : Lattice N) (r : Icc (0:ℝ) 1) : Cost cut r 1 1 1 :=
  (free r (Free.one cut)).mono norm_one.le

lemma Cost.add (h : Cost cut r A B a) (k : Cost cut r C D b) :
    Cost cut r (A+C) (B+D) (a+b) := by
  refine ⟨h.base.add k.base,(norm_add_le _ _).trans (add_le_add h.norm k.norm),?_⟩
  rw [show A+C-(B+D) = (A-B)+(C-D) by abel]
  refine (h.change.add k.change).mono ?_
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (by linarith only [norm_add_le B D]) r.property.1

lemma Cost.scale (h : Cost cut r A B a) (z : ℂ) :
    Cost cut r (z • A) (z • B) (‖z‖*a) := by
  refine ⟨h.base.scale z,(norm_smul z B).le.trans
    (mul_le_mul_of_nonneg_left h.norm (norm_nonneg _)),?_⟩
  rw [← smul_sub,norm_smul,← mul_sub,mul_left_comm r.val ‖z‖]
  exact h.change.scale _

lemma Cost.real (h : Cost cut r A B a) (s : ℝ) :
    Cost cut r (s • A) (s • B) (|s| * a) := by
  simpa only [Complex.coe_smul,Complex.norm_real,Real.norm_eq_abs] using h.scale (s:ℂ)

theorem Cost.mul (h : Cost cut r A B a) (k : Cost cut r C D b) :
    Cost cut r (A*C) (B*D) (a*b) := by
  refine ⟨h.base.mul k.base,(norm_mul_le B D).trans
    (mul_le_mul h.norm k.norm (norm_nonneg _) h.nonneg),?_⟩
  refine (Bound.change h.base k.base h.change k.change).mono
    ((add_le_add (mul_le_mul_of_nonneg_right h.slack k.change.nonneg) le_rfl).trans ?_)
  linarith only [mul_le_mul_of_nonneg_left (norm_mul_le B D) r.property.1]

theorem Cost.pow (h : Cost cut r A B a) (m : ℕ) : Cost cut r (A^m) (B^m) (a^m) := by
  induction m with
  | zero => simpa using one cut r
  | succ m ih =>
    rw [pow_succ,pow_succ,pow_succ]
    exact ih.mul h

end ChargeLimit.Relative
