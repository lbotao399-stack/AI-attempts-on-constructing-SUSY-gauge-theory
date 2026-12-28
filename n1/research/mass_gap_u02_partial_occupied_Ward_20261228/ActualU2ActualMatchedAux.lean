import XuGap.ActualU2StandardMatchedAux
import XuGap.ActualU2PairedSourceSupport
set_option linter.unusedVariables false
namespace XuGap.ActualU2ActualMatchedAux
noncomputable section
open scoped Matrix BigOperators
open Equiv Equiv.Perm ActualFiniteSU2OverlapU01 ActualU2ComplementPf ActualU2CoordinateSaturation
open ActualU2PairPfStandard ActualU2PairPfExact ActualU2AuxiliaryMatched ActualU2StandardMatchedAux
open ActualU2PairedSourceSupport ActualU2ChargeOrientation
variable {n s t:ℕ}
def physicalPairPermutation (hP:s+t=pairCount n) (hN:slotCount n=Nslots (s*2) t) :
    Equiv.Perm (Fin (Nslots (s*2) t)) :=
  (finCongr hN).permCongr (chargePairPerm n)
theorem physicalPairPermutation_even (hP:s+t=pairCount n) (hN:slotCount n=Nslots (s*2) t) :
    sign (physicalPairPermutation hP hN)=1 := by rw [physicalPairPermutation,sign_permCongr,chargePairPerm_even]
theorem flat_native_pair_slot (hP:s+t=pairCount n) (hN:slotCount n=Nslots (s*2) t)
    (i:Fin (s+t)) (b:Fin 2) :
    physicalPairPermutation hP hN (flatPairSplit s t (i,b)) =
      finCongr hN (originalPairSlot n (finCongr hP i,b)) := by
  unfold physicalPairPermutation originalPairSlot
  simp only [permCongr_apply,Equiv.trans_apply]
  congr 2
theorem actual_aux_reindex_pair (hP:s+t=pairCount n) (hN:slotCount n=Nslots (s*2) t) :
    (Matrix.reindex (finCongr hN) (finCongr hN) (orderedMatrix (-charge (n:=n)))).submatrix
      (physicalPairPermutation hP hN) (physicalPairPermutation hP hN) =
    splitPairMatrix s t (fun j=>-pairWeight n (finCongr hP j)) := by
  ext i j
  obtain ⟨⟨a,b⟩,rfl⟩:=(flatPairSplit s t).surjective i
  obtain ⟨⟨c,d⟩,rfl⟩:=(flatPairSplit s t).surjective j
  simp only [Matrix.submatrix_apply,flat_native_pair_slot hP hN,Matrix.reindex_apply,Equiv.symm_apply_apply,
    splitPairMatrix]
  rw [actual_aux_pair_matrix]
  unfold pairMatrix
  simp only [Prod.fst,Prod.snd,(finCongr hP).injective.eq_iff]
  split_ifs <;> simp_all
def physicalSelectedPairs (hP:s+t=pairCount n) (hN:slotCount n=Nslots (s*2) t)
    (σ:Equiv.Perm (Fin (s+t))) : Equiv.Perm (Fin (Nslots (s*2) t)) :=
  physicalPairPermutation hP hN * pairPermute s t σ

theorem actual_auxiliary_complete_pair_word (hP:s+t=pairCount n) (hN:slotCount n=Nslots (s*2) t)
    (σ:Equiv.Perm (Fin (s+t))) :
    orderedWord (Nslots (s*2) t) (s*2)
      (Matrix.reindex (finCongr hN) (finCongr hN) (orderedMatrix (-charge (n:=n))))
      (coordinateRows (s*2) t (physicalSelectedPairs hP hN σ)) =
      ∏ j:Fin t,-pairWeight n (finCongr hP (σ (Fin.natAdd s j))) := by
  have hs : sign (physicalSelectedPairs hP hN σ)=1 := by
    rw [physicalSelectedPairs,map_mul,physicalPairPermutation_even,pairPermute_even,mul_one]
  have ht : tailMatrix ((Matrix.reindex (finCongr hN) (finCongr hN) (orderedMatrix (-charge (n:=n)))).submatrix
      (physicalSelectedPairs hP hN σ) (physicalSelectedPairs hP hN σ)) =
      Matrix.reindex finProdFinEquiv finProdFinEquiv (pairMatrix (fun j=>-pairWeight n (finCongr hP (σ (Fin.natAdd s j))))) := by
    unfold physicalSelectedPairs
    rw [show (Matrix.reindex (finCongr hN) (finCongr hN) (orderedMatrix (-charge (n:=n)))).submatrix
      (⇑(physicalPairPermutation hP hN * pairPermute s t σ)) (⇑(physicalPairPermutation hP hN * pairPermute s t σ)) =
      (((Matrix.reindex (finCongr hN) (finCongr hN) (orderedMatrix (-charge (n:=n)))).submatrix
      (physicalPairPermutation hP hN) (physicalPairPermutation hP hN)).submatrix
        (pairPermute s t σ) (pairPermute s t σ)) from rfl,
      actual_aux_reindex_pair hP hN,standard_matched_pair_complement]
  rw [paired_complement_word (s*2) t _ _ _ ht,hs]
  norm_num
#print axioms physicalPairPermutation_even
#print axioms flat_native_pair_slot
#print axioms actual_aux_reindex_pair
#print axioms actual_auxiliary_complete_pair_word
end
end XuGap.ActualU2ActualMatchedAux
