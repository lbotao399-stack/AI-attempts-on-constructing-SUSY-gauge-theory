import ChargeLimit.SectorSupport

/-! A filtration on the physical Grassmann algebra. The inverse
contact transformation preserves the upper bound on degree. -/
noncomputable section
open Paper Matrix
namespace ChargeLimit.Sector
open ChargeLimit.Finite Contact
open Complex MeasureTheory Filter
open scoped Topology
variable {N : ℕ+} {k : ℕ}

inductive Degree : ℕ → Grassmann N → Prop where
  | one (n) : Degree n 1
  | add {n A B} : Degree n A → Degree n B → Degree n (A+B)
  | smul {n A} (z : ℂ) : Degree n A → Degree n (z • A)
  | append {n A} (p : Component N) : Degree n A → Degree (n+1) (A * gluino p)

namespace Degree
variable {n : ℕ} {A B : Grassmann N}

lemma zero (n : ℕ) : Degree n (0 : Grassmann N) := by
  simpa only [zero_smul] using smul (0:ℂ) (one (N:=N) n)

lemma sub (ha : Degree n A) (hb : Degree n B) : Degree n (A-B) := by
  simpa only [neg_one_smul,sub_eq_add_neg] using ha.add (hb.smul (-1))

lemma sum {ι : Type} [Fintype ι] (f : ι → Grassmann N) (h : ∀ i, Degree n (f i)) :
    Degree n (∑ i, f i) := by
  classical
  suffices ∀ s : Finset ι, Degree n (∑ i ∈ s, f i) from this _
  intro s
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact zero _
  | @insert i s hi ih => rw [Finset.sum_insert hi]; exact (h i).add ih

lemma raise (ha : Degree n A) : Degree (n+1) A := by
  induction ha with
  | one => exact one _
  | add _ _ h g => exact h.add g
  | smul z _ h => exact h.smul z
  | append p _ h => exact h.append p

lemma derivative (ha : Degree n A) (p : Component N) : Degree n (Paper.deriv p A) := by
  induction ha with
  | one => rw [Paper.deriv_one]; exact zero _
  | add _ _ h g => rw [map_add]; exact h.add g
  | smul z _ h => rw [map_smul]; exact h.smul z
  | append q h ih =>
    rw [show gluino q = gen q from rfl,deriv_gen]
    apply sub _ (ih.append q)
    split
    · exact h.raise
    exact zero _

theorem contracted (ha : Degree n A) (t : ℂ) : Degree n (wick N t A) := by
  induction ha with
  | one => rw [wick_unit]; exact one _
  | add _ _ h g => rw [map_add]; exact h.add g
  | smul z _ h => rw [map_smul]; exact h.smul z
  | append p _ h =>
    rw [wick_insert]
    refine (h.append p).add (sum _ fun r => ?_)
    rw [← wick_deriv]
    exact (h.derivative r).raise.smul _

end Degree
end ChargeLimit.Sector
