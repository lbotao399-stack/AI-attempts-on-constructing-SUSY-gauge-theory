import NullTwist.Quotient

/-! Factor the original Berezin integral through the exterior algebra for any real mass. Check the order of the slots before extending by linearity. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix
open LatticeGap LatticeDag LatticeDag.Ordered LatticeDag.Compact LatticeDag.BoundsSplit
open XuGap (ActualU1FiniteRegulator)
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open LatticeCharacter MeasureTheory
open LatticeDag.FieldNodes LatticeDag.Xi PairedWords
open LatticeGap.Xi
open OrderedIndex
open LatticeDag.OneMap LatticeDag.Symmetry
namespace NullTwist

open XuGap.OriginalMeasure.Occupied XuGap.Sprint01

variable {n : ℕ} [NeZero n]

theorem massive_mon (U : Config n) (m : ℝ) (l : List (Slot n)) :
    berezin U m (Exchange.mon l) = fieldKet U m (OrderedIndex.exterior n (Exchange.mon l)) := by
  rw [Exchange.berezin_mon, exterior_mon, letters_slots, field_read]
  congr 1
  funext j i
  exact (Pi.single_apply _ _ _).symm

theorem massive_read (U : Config n) (m : ℝ) (P : Obs n) :
    berezin U m P = fieldKet U m (OrderedIndex.exterior n P) := by
  induction Exchange.mem_mon P using Submodule.span_induction with
  | mem x h => obtain ⟨l,rfl⟩ := h; exact massive_mon U m l
  | zero => simp only [map_zero]
  | add x y _ _ h g => rw [map_add,map_add,map_add,h,g]
  | smul a x _ h => rw [map_smul,map_smul,map_smul,h]

theorem expect_congr (β m : ℝ) {A B : Config n → Obs n}
    (e : ∀ U, OrderedIndex.exterior _ (A U) = OrderedIndex.exterior _ (B U)) :
    LatticeGap.expect β m A = LatticeGap.expect β m B := by
  unfold LatticeGap.expect
  congr 1
  apply integral_congr_ae
  exact Eventually.of_forall fun U => by
    dsimp only
    rw [massive_read,massive_read U m (B U),e U]

omit [NeZero n] in
theorem product_congr {α : Type} (w : List α) {F G : α → Obs n}
    (e : ∀ p, OrderedIndex.exterior _ (F p) = OrderedIndex.exterior _ (G p)) :
    OrderedIndex.exterior _ (w.map F).prod = OrderedIndex.exterior _ (w.map G).prod := by
  rw [map_list_prod,map_list_prod,List.map_map,List.map_map]
  exact congrArg (fun H => (w.map H).prod) (funext e)

end NullTwist

#print axioms NullTwist.massive_mon
#print axioms NullTwist.massive_read
#print axioms NullTwist.expect_congr
#print axioms NullTwist.product_congr
