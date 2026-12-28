import XuGap.ActualU2CoordinateExtension
import XuGap.ActualU2SourcePolarization
import XuGap.ActualU2PfZeroPair
import XuGap.ActualU2ChargeExact
namespace XuGap.ActualU2PairedSourceSupport
noncomputable section
open scoped Matrix BigOperators
open Equiv ActualFiniteSU2OverlapU01 ActualU2ComplementPf ActualU2CoordinateSaturation ActualU2CoordinateExtension
open ActualU2SourcePolarization ActualU2PfZeroPair ActualU2ChargeOrientation ActualU2PairPfStandard
-- An arbitrary selected source coordinate and a remaining coordinate which
-- can contract only with that selected coordinate force the complementary Pf zero.
theorem unmatched_coordinate_source_zero (k r:ℕ)
    (A:Matrix (Fin (Nslots k r)) (Fin (Nslots k r)) ℂ)
    (g:Fin k→Fin (Nslots k r)) (i j:Fin (Nslots k r))
    (hi:i∉Set.range g) (hj:j∈Set.range g)
    (hrow:∀ l,l≠j→A i l=0) (hcol:∀ l,l≠j→A l i=0) :
    orderedWord (Nslots k r) k A (fun l=>Pi.single (g l) (1:ℂ))=0 := by
  by_cases hg:Function.Injective g
  · let π:=extendCoordinates k r g hg
    have hf : (fun l=>Pi.single (g l) (1:ℂ))=coordinateRows k r π := by
      funext l
      rw [coordinateRows,extendCoordinates_prefix]
    rw [hf,actual_coordinate_saturated_word]
    have he : ∃ p:Fin (r*2),π (splitSlots k r (.inr p))=i := by
      obtain ⟨x,hx⟩:=π.surjective i
      obtain ⟨s,hs⟩:=(splitSlots k r).surjective x
      rcases s with a|b
      · rw [←hs] at hx
        change extendCoordinates k r g hg (splitSlots k r (.inl a))=i at hx
        rw [extendCoordinates_prefix] at hx
        exact False.elim (hi ⟨a,hx⟩)
      · exact ⟨b,by rw [hs,hx]⟩
    obtain ⟨p,hp⟩:=he
    have htr (l:Fin (r*2)) : π (splitSlots k r (.inr l))≠j := by
      intro h
      exact extendCoordinates_tail_outside k r g hg l (h ▸ hj)
    have hr : ∀ l, tailMatrix (A.submatrix π π) p l=0 := by
      intro l
      change A (π (splitSlots k r (.inr p))) (π (splitSlots k r (.inr l)))=0
      rw [hp]
      exact hrow _ (htr l)
    have hc : ∀ l, tailMatrix (A.submatrix π π) l p=0 := by
      intro l
      change A (π (splitSlots k r (.inr l))) (π (splitSlots k r (.inr p)))=0
      rw [hp]
      exact hcol _ (htr l)
    rw [pf_zero_row_col r _ p hr hc,mul_zero]
  · exact repeated_coordinate_word_zero k r A g hg

def originalPairSlot (n:ℕ) : PairIndex (pairCount n) ≃ Fin (slotCount n) :=
    (pairCanonical n).trans (chargePairPerm n)
theorem actual_aux_pair_matrix (n:ℕ) (i j:PairIndex (pairCount n)) :
    orderedMatrix (-charge (n:=n)) (originalPairSlot n i) (originalPairSlot n j)=
      -(pairMatrix (pairWeight n) i j) := by
  have h:=ordered_charge_pair_reindex n
  have hh:=congrFun (congrFun h (pairCanonical n i)) (pairCanonical n j)
  change orderedMatrix (-charge (n:=n)) _ _=_
  change -(orderedMatrix (charge (n:=n)) (originalPairSlot n i) (originalPairSlot n j))=_
  congr 1
  simpa [originalPairSlot,Matrix.reindex_apply,Matrix.submatrix_apply] using hh.symm
theorem actual_aux_unmatched_support (n k r:ℕ) (hN:slotCount n=Nslots k r)
    (g:Fin k→Fin (Nslots k r)) (a:Fin (pairCount n)) (b:Fin 2)
    (hi:finCongr hN (originalPairSlot n (a,b))∉Set.range g)
    (hj:finCongr hN (originalPairSlot n (a,1-b))∈Set.range g) :
    orderedWord (Nslots k r) k (Matrix.reindex (finCongr hN) (finCongr hN) (orderedMatrix (-charge (n:=n))))
      (fun l=>Pi.single (g l) (1:ℂ))=0 := by
  apply unmatched_coordinate_source_zero k r _ g _ _ hi hj
  · intro l hl
    obtain ⟨p,rfl⟩:=((originalPairSlot n).trans (finCongr hN)).surjective l
    have hh:p≠(a,1-b) := by
      intro h
      exact hl (by rw [h];rfl)
    simp only [Matrix.reindex_apply,Matrix.submatrix_apply,Equiv.trans_apply,Equiv.symm_apply_apply]
    rw [actual_aux_pair_matrix]
    rcases p with ⟨a',b'⟩
    have h : a=a' → b'=b := by
      intro ha; subst a'
      fin_cases b <;> fin_cases b' <;> simp_all
    by_cases ha:a=a'
    · rw [h ha,←ha]
      fin_cases b <;> simp [pairMatrix]
    · simp [pairMatrix,ha]
  · intro l hl
    obtain ⟨p,rfl⟩:=((originalPairSlot n).trans (finCongr hN)).surjective l
    have hh:p≠(a,1-b) := by
      intro h
      exact hl (by rw [h];rfl)
    simp only [Matrix.reindex_apply,Matrix.submatrix_apply,Equiv.trans_apply,Equiv.symm_apply_apply]
    rw [actual_aux_pair_matrix]
    rcases p with ⟨a',b'⟩
    have h : a'=a → b'=b := by
      intro ha; subst a'
      fin_cases b <;> fin_cases b' <;> simp_all
    by_cases ha:a'=a
    · rw [h ha,ha]
      fin_cases b <;> simp [pairMatrix]
    · simp [pairMatrix,ha]
#print axioms unmatched_coordinate_source_zero
#print axioms actual_aux_pair_matrix
#print axioms actual_aux_unmatched_support
end
end XuGap.ActualU2PairedSourceSupport
