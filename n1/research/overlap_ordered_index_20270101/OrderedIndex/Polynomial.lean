import OrderedIndex.Selection
import PairedWords.OrderedBasis

/-! Both field orders act on the entire free algebra, without removing the kernel of the overlap. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators Matrix ComplexConjugate
open LatticeGap LatticeDag LatticeDag.Ordered
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure XuGap.OriginalMeasure.Occupied
open XuGap.Sprint01
namespace OrderedIndex

variable {n : ℕ}

theorem ordered_polynomial [NeZero n] (U : Config n) (P : Obs n) :
    berezin U 0 (order P) = centeredField U (exterior n P) := by
  induction Exchange.mem_mon P using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨l,rfl⟩ := hx
    rw [PairedWords.order_mon, ordered_read, exterior_mon]
  | zero => simp only [map_zero]
  | add _ _ _ _ h g => rw [map_add, map_add, map_add, map_add, h, g]
  | smul a _ _ h => rw [map_smul, map_smul, map_smul, map_smul, h]

theorem exterior_row (u : Test (Slot n)) : exterior n (LatticeGap.row u) = gen u := by
  simpa only [LatticeGap.row, map_sum, map_smul, exterior_letter, gen] using
    congrArg (ExteriorAlgebra.ι ℂ) (unit_expand u)

theorem exterior_onto : Surjective (exterior n) := by
  intro a
  induction a using CliffordAlgebra.right_induction with
  | algebraMap c => exact ⟨algebraMap ℂ _ c, AlgHom.commutes _ c⟩
  | add a b ia ib =>
    obtain ⟨P,rfl⟩ := ia
    obtain ⟨Q,rfl⟩ := ib
    exact ⟨P+Q,map_add _ _ _⟩
  | mul_ι u a ih =>
    obtain ⟨P,rfl⟩ := ih
    exact ⟨P * LatticeGap.row u, by rw [map_mul, exterior_row]; rfl⟩

end OrderedIndex

#print axioms OrderedIndex.ordered_polynomial
#print axioms OrderedIndex.exterior_row
#print axioms OrderedIndex.exterior_onto
