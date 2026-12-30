import XuGap.WardResolventLeaf

/-!
# A finite partition at the original shifted mass

The cell tests are ordinary intervals in the measured resolvent
trace. The sets are frozen when differentiating probabilities.
For t at most one the number of labels is at most one more than
the complex slot count.
-/

noncomputable section
open MeasureTheory Set Function
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open XuGap.ActualU1SourceWellDefinedU01
open XuGap.WardGram
namespace XuGap.WardResolvent

variable {n : ℕ} [NeZero n] (m t : ℝ)

def bin (i : Fin (slotCount n + 1)) : Set (Config n) :=
  reading m 1 t ⁻¹' Ico (i.val:ℝ) ((i.val:ℝ)+1)

theorem bin_measurable (ht : 0 < t) (i : Fin (slotCount n + 1)) :
    MeasurableSet (bin (n := n) m t i) :=
  measurableSet_Ico.preimage (reading_cont _ _ _ ht).measurable

theorem bins_disjoint :
    Pairwise (Disjoint on bin (n := n) m t) := by
  intro i j hij
  apply Set.disjoint_left.mpr
  intro x hx hy
  have hi : (i.val:ℝ) ≤ reading m 1 t x ∧ reading m 1 t x < (i.val:ℝ)+1 := hx
  have hj : (j.val:ℝ) ≤ reading m 1 t x ∧ reading m 1 t x < (j.val:ℝ)+1 := hy
  have h : i.val < j.val + 1 := by exact_mod_cast (hi.1.trans_lt hj.2)
  have h' : j.val < i.val + 1 := by exact_mod_cast (hj.1.trans_lt hi.2)
  exact hij (Fin.ext (by omega))

theorem reading_cap (ht : 0 < t) (U : Config n) : reading m 1 t U ≤ slotCount n := by
  have h := count_range (orderedMatrix (majoranaExtension U m)) 1 t ht
  rw [reading,first_count]
  rw [Fintype.card_fin] at h
  linarith

theorem bins_cover (ht : 0 < t) :
    ⋃ i, bin (n := n) m t i = univ := by
  apply Set.eq_univ_of_forall
  intro U
  have h : ⌊reading m 1 t U⌋₊ ≤ slotCount n := Nat.floor_le_of_le (reading_cap m t ht U)
  refine mem_iUnion.mpr ⟨⟨_,Nat.lt_succ_of_le h⟩,?_⟩
  exact ⟨Nat.floor_le (reading_nn _ _ _ ht _),Nat.lt_floor_add_one _⟩

theorem bin_budget (β : ℝ) (e : Even n) (ht : 0 < t) (i : Fin (slotCount n + 1)) :
    budget β m t (bin (n := n) m t i) (1+t^2) := by
  rw [← mul_one (1+t^2)]
  refine terminal β m t e ht (bin_measurable m t ht i) ?_
  intro U hU V hV
  have h : reading m 1 t U < (i.val:ℝ)+1 := hU.2
  have h' : (i.val:ℝ) ≤ reading m 1 t V := hV.1
  linarith

#print axioms XuGap.WardResolvent.bin
#print axioms XuGap.WardResolvent.bin_measurable
#print axioms XuGap.WardResolvent.bins_disjoint
#print axioms XuGap.WardResolvent.reading_cap
#print axioms XuGap.WardResolvent.bins_cover
#print axioms XuGap.WardResolvent.bin_budget

end XuGap.WardResolvent
