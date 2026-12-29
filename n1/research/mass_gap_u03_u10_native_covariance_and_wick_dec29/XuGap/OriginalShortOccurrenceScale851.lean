import XuGap.OriginalShortIntersectionTree851
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
namespace XuGap.NativeSchwartz
open scoped BigOperators
/-- A finite part of the actual converging rooted activity majorant.
Count additional selected occurrences, not repeated tests on one
physical seed. Rescaling all these weights and undoing k of them
keeps the same source and same signed coefficient's absolute bound. -/
theorem originalShortOccurrenceScale851 {ι:Type*}[DecidableEq ι]
    (s:Finset ι)(n:ι→ℕ)(w:ι→ℝ)(r:ℝ)(hr:1≤r)(hw:∀ i∈s,0≤w i)(k:ℕ):
    (∑ i∈s.filter (fun i=>k≤n i),w i)≤
      (r^k)⁻¹*(∑ i∈s,r^(n i)*w i):=by
  have hp:0<r:=by linarith
  have hpK:0<r^k:=pow_pos hp _
  have hScale:r^k*(∑ i∈s.filter (fun i=>k≤n i),w i)≤∑ i∈s,r^(n i)*w i:=by
    rw [Finset.mul_sum]
    calc
      _≤∑ i∈s.filter (fun i=>k≤n i),r^(n i)*w i:=by
        apply Finset.sum_le_sum
        intro i hi
        obtain ⟨his,hin⟩:=Finset.mem_filter.mp hi
        exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hr hin) (hw i his)
      _≤_:=Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun i hi _=>mul_nonneg (pow_nonneg hp.le _) (hw i hi))
  have hh:=mul_le_mul_of_nonneg_left hScale (inv_nonneg.mpr hpK.le)
  rw [←mul_assoc,inv_mul_cancel₀ hpK.ne',one_mul] at hh
  exact hh
#print axioms originalShortOccurrenceScale851
end XuGap.NativeSchwartz
