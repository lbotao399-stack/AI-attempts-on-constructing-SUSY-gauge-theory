import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace NativePositivePacketRelativeAttachments

theorem positive_warning_resum (r c : ℝ)
    (hr : 0 ≤ r) (hc : 0 ≤ c) (h1 : c ≤ 1) :
    0 ≤ 1+c*(r-1) := by
  have h := mul_nonneg hc hr
  linarith

theorem relative_min (a w u p x : ℝ)
    (hw : 0 < w) (hx : x ≤ a*w) (hy : x ≤ a*u*p) :
    x/w ≤ min a (a*u*p/w) := by
  apply le_min
  · exact (div_le_iff₀ hw).2 hx
  · exact div_le_div_of_nonneg_right hy hw.le

theorem restore_weight (x w : ℝ) (hw : w ≠ 0) :
    w*(x/w)=x := by field_simp

theorem inverse_shift (w w' t : ℝ) (hw' : 0 < w')
    (h : w*Real.exp (-t) ≤ w') : w/w' ≤ Real.exp t := by
  rw [div_le_iff₀ hw']
  have hp := Real.exp_pos t
  have hh := mul_le_mul_of_nonneg_right h hp.le
  rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one] at hh
  simpa [mul_comm] using hh

theorem ratio_difference {K : Type*} [Field K] (q d n : K) (hd : 1+d ≠ 0) :
    (q+n)/(1+d)-q=(n-q*d)/(1+d) := by field_simp; ring

theorem no_optional_owner {B E F : Type*} [DecidableEq B] [DecidableEq F]
    (bs : Finset B) (rep : B→F) (flags : E→Finset F) (e : E)
    (h : flags e = ∅) :
    bs.filter (fun b=> rep b ∈ flags e) = ∅ := by simp [h]

theorem owner_unique {B E F : Type*} [DecidableEq F]
    (rep : B→F) (flags : E→Finset F) (b : B) (e e' : E)
    (h : Disjoint (flags e) (flags e'))
    (he : rep b ∈ flags e) (he' : rep b ∈ flags e') : False :=
  Finset.disjoint_left.mp h he he'

end NativePositivePacketRelativeAttachments

#print axioms NativePositivePacketRelativeAttachments.positive_warning_resum
#print axioms NativePositivePacketRelativeAttachments.relative_min
#print axioms NativePositivePacketRelativeAttachments.restore_weight
#print axioms NativePositivePacketRelativeAttachments.inverse_shift
#print axioms NativePositivePacketRelativeAttachments.ratio_difference
#print axioms NativePositivePacketRelativeAttachments.no_optional_owner
#print axioms NativePositivePacketRelativeAttachments.owner_unique
