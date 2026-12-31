import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace IntactAirPartialCompactBridge

/-- Literal old sieve, cut and gap cancel before summing selected payloads. -/
theorem scalar_compensation (β C F : ℝ) :
    Real.exp (-β*C) * Real.exp (β*F) * Real.exp (-β*(F-C))=1 := by
  rw [← Real.exp_add,← Real.exp_add]
  have h : -β*C+β*F+-β*(F-C)=0 := by ring
  rw [h, Real.exp_zero]

/-- Actual intact ticket support makes the raw core redundant. -/
theorem core_redundant (ticket : ℝ) (core : Prop) [Decidable core]
    (h : ticket≠0 → core) :
    (if core then ticket else 0)=ticket := by
  by_cases hc : core
  · simp [hc]
  · have hz : ticket=0 := by by_contra hne; exact hc (h hne)
    simp [hc,hz]

/-- The same indicator is retained on all signed selected terms; complement
cancellation is a statement only about their full sum. -/
theorem signed_complement {ι : Type*} (I : Finset ι) (f : ι → ℝ)
    (core : Prop) [Decidable core] (h : (∑ i∈I,f i)≠0 → core) :
    ∑ i∈I, (if core then 0 else f i) = 0 := by
  by_cases hc : core
  · simp [hc]
  · have hz : (∑ i∈I,f i)=0 := by by_contra hne; exact hc (h hne)
    simp [hc,hz]

/-- A true fixed tag can be inserted as indicator under the joint tag sum. -/
theorem selected_tag {ι : Type*} [DecidableEq ι] (I : Finset ι)
    (k : ι) (hk : k∈I) (w f : ι→ℝ) :
    ∑ j∈I, (if j=k then w j*f j else 0) = w k*f k := by
  simp [Finset.sum_ite_eq',hk]

/-- Keep the same true compact scalar denominator as an outer factor. -/
theorem outer_normalizer (Z integral : ℝ) (hZ : Z≠0) :
    Z*(integral/Z)=integral := by
  rw [mul_comm,div_mul_cancel₀ _ hZ]

/-- One ball and endpoint reach: outside 10 B+r+1 implies each read endpoint
outside 10 B, not merely its anchor. -/
theorem hot_endpoint (d seedToRead readToEnd B r : ℝ)
    (h : d≤seedToRead+readToEnd+r)
    (hd : 10*B+r+1<d) (he : readToEnd≤1) :
    10*B<seedToRead := by linarith

#print axioms scalar_compensation
#print axioms core_redundant
#print axioms signed_complement
#print axioms selected_tag
#print axioms outer_normalizer
#print axioms hot_endpoint
end IntactAirPartialCompactBridge
