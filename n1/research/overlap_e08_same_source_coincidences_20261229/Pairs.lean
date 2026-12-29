import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity


noncomputable section
namespace Overlap.CoincidentSource
set_option maxHeartbeats 1000000

open Finset

variable {ι κ R E : Type*} [CommRing R]

/-- With the partial matching fixed, the subset is the choice of
    its inner pairs. The factor g uses the two still-active endpoints. -/
def alternatives (t : Finset ι) (g : ι → R) : R :=
  ∑ s ∈ t.powerset, ∏ i ∈ s, -g i

theorem paired_mask (t : Finset ι) (g : ι → R) :
    alternatives t g = ∏ i ∈ t, (1 - g i) := by
  simpa only [alternatives, sub_eq_add_neg] using
    (prod_one_add (f := fun i => -g i) t).symm

theorem includes_both (t : Finset ι) (s : Finset κ)
    (u v : ι → κ) (G : κ → R) (Y : κ → R) (C : ι → R) :
    (∑ a ∈ t.powerset, ((∏ i ∈ s, G i * Y i) *
      (∏ i ∈ t, C i)) * (∏ j ∈ a, -(G (u j) * G (v j)))) =
    (∏ i ∈ s, G i * Y i) * ∏ j ∈ t, C j * (1 - G (u j) * G (v j)) := by
  rw [← mul_sum, prod_mul_distrib (s := t), ← mul_assoc]
  exact congrArg (fun x => ((∏ i ∈ s, G i * Y i) * ∏ i ∈ t, C i) * x)
    (paired_mask t (fun i => G (u i) * G (v i)))

theorem cancellation (t : Finset ι) (ne : t.Nonempty) (c : R) :
    ∑ a ∈ t.powerset, c * (-1 : R)^a.card = 0 := by
  rw [← mul_sum]
  have h : alternatives t (fun _ => (1 : R)) = 0 := by
    rw [paired_mask]
    exact prod_eq_zero ne.choose_spec (sub_self (1 : R))
  simpa only [alternatives, prod_const] using congrArg (c * ·) h |>.trans (mul_zero c)

theorem after_pairing [AddCommGroup E] (t : Finset ι) (ne : t.Nonempty)
    (c : R) (read : R →+ E) :
    ∑ a ∈ t.powerset, read (c * (-1 : R)^a.card) = 0 := by
  rw [← map_sum, cancellation t ne, map_zero]

theorem all_empty (c : R) :
    ∑ a ∈ (∅ : Finset ι).powerset, c * (-1 : R)^a.card = c := by simp

/-- A pair may receive its two copies from different calculations.
    Their exact mismatch is the product of their differences. -/
theorem disturbed [DecidableEq ι] (t : Finset ι) (w c : ι → R) :
    (∑ a ∈ t.powerset, (∏ i ∈ a, -w i) * ∏ i ∈ t \ a, c i) =
      ∏ i ∈ t, (c i - w i) := by
  simpa only [sub_eq_add_neg, add_comm] using
    (prod_add (fun i => -w i) c t).symm

theorem one_match [DecidableEq ι] (t : Finset ι) (w c : ι → R)
    (a : ι) (ha : a ∈ t) (eq : c a = w a) :
    (∑ b ∈ t.powerset, (∏ i ∈ b, -w i) * ∏ i ∈ t \ b, c i) = 0 := by
  rw [disturbed]
  exact prod_eq_zero ha (sub_eq_zero.mpr eq)

#print axioms Overlap.CoincidentSource.alternatives
#print axioms Overlap.CoincidentSource.paired_mask
#print axioms Overlap.CoincidentSource.includes_both
#print axioms Overlap.CoincidentSource.cancellation
#print axioms Overlap.CoincidentSource.after_pairing
#print axioms Overlap.CoincidentSource.all_empty
#print axioms Overlap.CoincidentSource.disturbed
#print axioms Overlap.CoincidentSource.one_match

end Overlap.CoincidentSource
