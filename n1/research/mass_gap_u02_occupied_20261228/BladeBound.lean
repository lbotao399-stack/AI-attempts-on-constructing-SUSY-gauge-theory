import XuGap.PhysicalList

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Finset XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.OriginalMeasure.Occupied

/-!
# The packed volume and the top-degree evaluation

The volume has the repository's packed pair order. Its orientation
relative to the original Berezin order was fixed in PackedRows.
-/

open ExteriorAlgebra
variable {I : Type} [Fintype I] [DecidableEq I] {k : ℕ}

theorem coordinate_blades (V : Ket I)
    (h : ∀ s : Fin k → I, Function.Injective s → V (blade (unitRow ∘ s)) = 0)
    (f : Fin k → Test I) : V (blade f) = 0 := by
  have d : V.compAlternatingMap (ιMulti ℂ k) = 0 := by
    apply Basis.ext_alternating (Pi.basisFun ℂ I)
    intro s hs
    have a : (Pi.basisFun ℂ I : I → Test I) = unitRow := by
      funext i
      exact Pi.basisFun_apply _ _ _
    rw [a,LinearMap.compAlternatingMap_apply,AlternatingMap.zero_apply]
    exact h s hs
  exact AlternatingMap.congr_fun d f

omit [DecidableEq I] in
theorem blade_excess (h : Fintype.card I < k) (f : Fin k → Test I) : blade f = 0 := by
  have d : (ιMulti ℂ k : Test I [⋀^Fin k]→ₗ[ℂ] Bra I) = 0 := by
    apply Basis.ext_alternating (Pi.basisFun ℂ I)
    intro s hs
    have r := Fintype.card_le_of_injective s hs
    rw [Fintype.card_fin] at r
    exact (not_le.mpr h r).elim
  exact AlternatingMap.congr_fun d f

variable {n : ℕ} [NeZero n]
attribute [local instance] slot_nonzero

def volumeBra (n : ℕ) [NeZero n] : Bra (Slot n) := blade (packedRows n (slotCount n))

def volumeBasis (n : ℕ) : Basis (Fin (slotCount n)) ℂ (Test (Slot n)) :=
  (Pi.basisFun ℂ (Slot n)).reindex ((packed n).trans (slotOrder n).symm).symm

theorem volume_rows : (volumeBasis n : Fin (slotCount n) → Test (Slot n)) =
    packedRows n (slotCount n) := by
  funext i
  rw [volumeBasis,Basis.reindex_apply,Pi.basisFun_apply]
  change unitRow ((slotOrder n).symm (packed n i)) = unitRow (labelAt n i.val)
  rw [labelAt,show posAt _ i.val = i by exact Fin.ext (Nat.mod_eq_of_lt i.isLt)]

theorem top_ext (V : Ket (Slot n)) (h : V (volumeBra n) = 0)
    (f : Fin (slotCount n) → Test (Slot n)) : V (blade f) = 0 := by
  have d : V.compAlternatingMap (ιMulti ℂ (slotCount n)) = 0 := by
    apply (AlternatingMap.map_basis_eq_zero_iff (volumeBasis n) _).mp
    rw [volume_rows]
    exact h
  exact AlternatingMap.congr_fun d f

#print axioms XuGap.OriginalMeasure.Occupied.coordinate_blades
#print axioms XuGap.OriginalMeasure.Occupied.blade_excess
#print axioms XuGap.OriginalMeasure.Occupied.volume_rows
#print axioms XuGap.OriginalMeasure.Occupied.top_ext

end XuGap.OriginalMeasure.Occupied
