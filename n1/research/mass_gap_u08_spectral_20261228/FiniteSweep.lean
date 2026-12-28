import XuGap.ProjectedClosed

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Finset XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.OriginalMeasure.Occupied

/-!
# Reading a finite positive spectrum by descending distinct heights

Zero is a stopping symbol. A tie always contributes its whole eigenspace.
-/

def belowSet (S : Finset ℝ) (b : ℝ) := S.filter fun s => 0 < s ∧ s < b

def lastBelow (S : Finset ℝ) (b : ℝ) :=
  (insert 0 (belowSet S b)).max' (insert_nonempty _ _)

variable (S : Finset ℝ) (b : ℝ)

theorem lastBelow_nn : 0 ≤ lastBelow S b :=
  le_max' _ _ (mem_insert_self 0 (belowSet S b))

theorem le_lastBelow {s : ℝ} (h : s ∈ belowSet S b) : s ≤ lastBelow S b :=
  le_max' _ _ (mem_insert_of_mem h)

theorem lastBelow_mem (h : 0 < lastBelow S b) : lastBelow S b ∈ belowSet S b :=
  (mem_insert.mp (max'_mem _ (insert_nonempty _ _))).resolve_left h.ne'

theorem lastBelow_test {a : ℝ} (ha : 0 < a) :
    a ≤ lastBelow S b ↔ ∃ s ∈ S, a ≤ s ∧ s < b := by
  constructor
  · intro h
    obtain ⟨hs,_,u⟩ := mem_filter.mp (lastBelow_mem S b (ha.trans_le h))
    exact ⟨_,hs,h,u⟩
  · rintro ⟨s,hs,t,u⟩
    exact t.trans (le_lastBelow S b (mem_filter.mpr ⟨hs,ha.trans_le t,u⟩))

theorem below_erase (h : 0 < lastBelow S b) :
    belowSet S (lastBelow S b) = (belowSet S b).erase (lastBelow S b) := by
  have d := (mem_filter.mp (lastBelow_mem S b h)).2.2
  ext s
  constructor
  · intro hs
    obtain ⟨p,q,t⟩ := mem_filter.mp hs
    exact mem_erase.mpr ⟨t.ne,mem_filter.mpr ⟨p,q,t.trans d⟩⟩
  · intro hs
    obtain ⟨p,q⟩ := mem_erase.mp hs
    obtain ⟨m,t,_⟩ := mem_filter.mp q
    exact mem_filter.mpr ⟨m,t,lt_of_le_of_ne (le_lastBelow S b q) p⟩

theorem below_empty (h : ¬0 < lastBelow S b) : belowSet S b = ∅ := by
  apply eq_empty_of_forall_not_mem
  intro s hs
  exact h ((mem_filter.mp hs).2.1.trans_le (le_lastBelow S b hs))

variable {M : Type} [AddCommMonoid M]

def readBelow (S : Finset ℝ) (f : ℝ → M) : ℕ → ℝ → M
  | 0, _ => 0
  | k+1, t =>
    if 0 < lastBelow S t then
      readBelow S f k (lastBelow S t) + f (lastBelow S t)
    else 0

theorem readBelow_eq (f : ℝ → M) (k : ℕ) (h : (belowSet S b).card ≤ k) :
    readBelow S f k b = ∑ s ∈ belowSet S b, f s := by
  induction k generalizing b with
  | zero =>
    have e : belowSet S b = ∅ := card_eq_zero.mp (Nat.eq_zero_of_le_zero h)
    rw [readBelow,e,sum_empty]
  | succ k ih =>
    rw [readBelow]
    split
    · next t =>
      have p := lastBelow_mem S b t
      have d : (belowSet S (lastBelow S b)).card ≤ k := by
        rw [below_erase S b t,card_erase_of_mem p]
        omega
      rw [ih _ d,below_erase S b t,sum_erase_add _ f p]
    · next t => rw [below_empty S b t,sum_empty]

#print axioms XuGap.OriginalMeasure.Occupied.lastBelow_nn
#print axioms XuGap.OriginalMeasure.Occupied.le_lastBelow
#print axioms XuGap.OriginalMeasure.Occupied.lastBelow_mem
#print axioms XuGap.OriginalMeasure.Occupied.lastBelow_test
#print axioms XuGap.OriginalMeasure.Occupied.below_erase
#print axioms XuGap.OriginalMeasure.Occupied.below_empty
#print axioms XuGap.OriginalMeasure.Occupied.readBelow_eq

end XuGap.OriginalMeasure.Occupied
