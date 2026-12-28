import XuGap.ActualU2AuxiliaryMatched
namespace XuGap.ActualU2StandardMatchedAux
noncomputable section
open scoped Matrix BigOperators
open Equiv Equiv.Perm ActualFiniteSU2OverlapU01 ActualU2ComplementPf ActualU2CoordinateSaturation
open ActualU2PairPfStandard ActualU2PairPfExact ActualU2AuxiliaryMatched
def flatPairSplit (s t:ℕ) : PairIndex (s+t) ≃ Fin (Nslots (s*2) t) :=
  (finProdFinEquiv (m:=s+t) (n:=2)).trans (finCongr (by unfold Nslots; ring))
def splitPairMatrix (s t:ℕ) (b:Fin (s+t)→ℂ) : Matrix (Fin (Nslots (s*2) t)) (Fin (Nslots (s*2) t)) ℂ :=
  Matrix.reindex (flatPairSplit s t) (flatPairSplit s t) (pairMatrix b)
def pairPermute (s t:ℕ) (σ:Equiv.Perm (Fin (s+t))) : Equiv.Perm (Fin (Nslots (s*2) t)) :=
  (flatPairSplit s t).permCongr (prodCongrLeft (fun _:Fin 2=>σ))
theorem pairPermute_even (s t:ℕ) (σ:Equiv.Perm (Fin (s+t))) : sign (pairPermute s t σ)=1 := by
  rw [pairPermute,sign_permCongr,sign_prodCongrLeft]
  simp [Fin.prod_univ_two,Int.units_mul_self]
theorem pair_tail_index (s t:ℕ) (a:Fin t) (b:Fin 2) :
    splitSlots (s*2) t (.inr (finProdFinEquiv (a,b))) =
      flatPairSplit s t (Fin.natAdd s a,b) := by
  apply Fin.ext
  simp [splitSlots,flatPairSplit,finProdFinEquiv,finSumFinEquiv,Fin.natAdd]
  ring
theorem standard_matched_pair_complement (s t:ℕ) (b:Fin (s+t)→ℂ)
    (σ:Equiv.Perm (Fin (s+t))) :
    tailMatrix ((splitPairMatrix s t b).submatrix (pairPermute s t σ) (pairPermute s t σ)) =
      Matrix.reindex finProdFinEquiv finProdFinEquiv (pairMatrix (fun j=>b (σ (Fin.natAdd s j)))) := by
  ext i j
  obtain ⟨⟨a,x⟩,rfl⟩:=(finProdFinEquiv (m:=t) (n:=2)).surjective i
  obtain ⟨⟨c,y⟩,rfl⟩:=(finProdFinEquiv (m:=t) (n:=2)).surjective j
  simp only [tailMatrix,Matrix.submatrix_apply,pair_tail_index,splitPairMatrix,Matrix.reindex_apply,pairPermute,
    permCongr_apply,Equiv.symm_apply_apply]
  change pairMatrix b (σ (Fin.natAdd s a),x) (σ (Fin.natAdd s c),y)=_
  unfold pairMatrix
  simp [σ.injective.eq_iff,Fin.natAdd_inj]
theorem standard_matched_pair_word (s t:ℕ) (b:Fin (s+t)→ℂ)
    (σ:Equiv.Perm (Fin (s+t))) :
    orderedWord (Nslots (s*2) t) (s*2) (splitPairMatrix s t b) (coordinateRows (s*2) t (pairPermute s t σ)) =
      ∏ j:Fin t,b (σ (Fin.natAdd s j)) := by
  rw [paired_complement_word (s*2) t _ _ _ (standard_matched_pair_complement s t b σ),
    pairPermute_even]
  norm_num
#print axioms pairPermute_even
#print axioms pair_tail_index
#print axioms standard_matched_pair_complement
#print axioms standard_matched_pair_word
end
end XuGap.ActualU2StandardMatchedAux
