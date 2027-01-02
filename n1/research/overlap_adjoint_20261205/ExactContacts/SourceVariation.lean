import ExactContacts.WordVariation
import ExactContacts.Magnetic
import ExactContacts.DeflateMass

/-!
# Physical ordered source control on both overlap backgrounds
-/

noncomputable section
open scoped Matrix ComplexConjugate Matrix.L2OpNorm
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure XuGap.OriginalMeasure.Occupied
open XuGap.WardGram
open Filter Topology

namespace ExactContacts.Majorana

variable {N k : ℕ} [NeZero N]

variable {n : ℕ} [NeZero n] {D V : Op n}
attribute [local instance] slot_nonzero

omit [NeZero n] in
theorem in_frame (v : star V * V = 1) :
    star (orderedMatrix (charge * V)) * orderedMatrix (charge * V) = 1 := by
  apply order_unitary
  rw [star_mul,mul_assoc,←mul_assoc (star charge),charge_isometry,one_mul,v]

theorem pencil_bound (v : star V * V = 1) (d : D = (1/2:ℂ) • (1+V))
    {m : ℝ} (p : -1 ≤ m) (q : m ≤ 1) :
    ‖orderedMatrix (charge * Marked.deformed D m)‖ ≤ 1 := by
  have a := two_upper _ _ (first_unit n) (in_frame v)
    (a:=(1+m)/2) (b:=(1-m)/2) (by linarith) (by linarith)
  have h : Marked.deformed D m = (((1+m)/2:ℝ):ℂ) • (1 : Op n) +
      (((1-m)/2:ℝ):ℂ) • V := by
    unfold Marked.deformed
    rw [d]
    push_cast
    module
  rw [h,mul_add,mul_smul_comm,mul_smul_comm,mul_one]
  exact a.trans (by linarith)

theorem pencil_slope (v : star V * V = 1) (d : D = (1/2:ℂ) • (1+V)) :
    ‖orderedMatrix (charge * (1-D))‖ ≤ 1 := by
  have h : 1-D = (1/2:ℂ) • (1 + -V) := by rw [d]; module
  have t := pencil_bound (D:=1-D) (V:=-V) (by rw [star_neg,neg_mul_neg,v]) h
    (m:=0) (by norm_num) zero_le_one
  rwa [Marked.deformed_zero] at t

omit [NeZero n] in
theorem pencil_skew (s : Skew (orderedMatrix (charge * D))) :
    Skew (orderedMatrix (charge * (1-D))) := by
  have t := Marked.skew_ordered (charge_transpose (n:=n))
  rw [mul_sub,mul_one]
  change Skew (orderedMatrix charge - orderedMatrix (charge * D))
  intro i j
  rw [Matrix.sub_apply,Matrix.sub_apply,t i j,s i j,neg_sub_neg,neg_sub]

end ExactContacts.Majorana
