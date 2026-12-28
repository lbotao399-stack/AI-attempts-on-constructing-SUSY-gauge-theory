import XuGap.ActualU2CompletePairOccupationAction
import XuGap.ActualU2ExteriorContactProduct
namespace XuGap.ActualU2FullPairOrder
noncomputable section
open ActualU2PairParticleHole ActualU2PairWordDeletion ActualU2CompletePairOccupationAction
open ActualU2ExteriorContactProduct
variable {p:ℕ}
def pairCreateTerm (a:Fin p):PFock p:=ExteriorAlgebra.ι ℂ (basisVec (a,0))*ExteriorAlgebra.ι ℂ (basisVec (a,1))
theorem fullPairWord_product (L:List (Fin p)):
    coordinateWord (fullPairSelection L)=(L.map pairCreateTerm).prod := by
  induction L with
  | nil=>rfl
  | cons a L ih=>
    simp [coordinateWord,fullPairSelection,pairCreateTerm,List.flatMap_cons,mul_assoc] at *
    rw [ih]
theorem pairCreateTerm_commute (a b:Fin p):Commute (pairCreateTerm a) (pairCreateTerm b) := by
  simpa [pairCreateTerm,pairTerm] using pairTerm_commute (1:ℂ) 1
    (basisVec (a,0)) (basisVec (a,1)) (basisVec (b,0)) (basisVec (b,1))
theorem fullPairWord_perm (L M:List (Fin p)) (h:L.Perm M):
    coordinateWord (fullPairSelection L)=coordinateWord (fullPairSelection M) := by
  rw [fullPairWord_product,fullPairWord_product]
  induction h with
  | nil=>rfl
  | cons a _ ih=>simp [ih]
  | swap a b L=>simp only [List.map_cons,List.prod_cons,←mul_assoc]; rw [(pairCreateTerm_commute b a).eq]
  | trans _ _ h1 h2=>exact h1.trans h2
#print axioms fullPairWord_product
#print axioms pairCreateTerm_commute
#print axioms fullPairWord_perm
end
end XuGap.ActualU2FullPairOrder
