import Orientation
import XuGap.ActualU2QuaternionicBasis

/-!
# Convert the quaternionic basis into ordered orthonormal columns
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1350000
set_option maxRecDepth 4000

open Module Submodule
open XuGap.ActualU2QuaternionicBasis
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {J : E → E} {S : Submodule ℂ E} {L : List (E × E)}

def pairColumn (L : List (E × E)) (i : Lines L.length) : E :=
  if i.2 = 0 then (L.get i.1).1 else (L.get i.1).2

theorem get_pair (h : GoodPairs J S L) (i : Fin L.length) :
    pairColumn L (i,1) = -J (pairColumn L (i,0)) := by
  simpa [pairColumn] using (h.1 (L.get i) (List.get_mem L i)).2.2.1

theorem pair_cross (h : GoodPairs J S L) (i j : Fin L.length) (lt : i < j)
    (r s : Fin 2) : ⟪pairColumn L (i,r),pairColumn L (j,s)⟫_ℂ = 0 := by
  obtain ⟨a,b,c,d⟩ := List.pairwise_iff_get.mp h.2.1 i j lt
  fin_cases r <;> fin_cases s <;> simp [pairColumn] <;> assumption

theorem pair_diagonal (h : GoodPairs J S L) (i : Fin L.length) (r s : Fin 2) :
    ⟪pairColumn L (i,r),pairColumn L (i,s)⟫_ℂ =
      if (i,r)=(i,s) then 1 else 0 := by
  obtain ⟨_,_,_,a,b,c⟩ := h.1 (L.get i) (List.get_mem L i)
  have d := inner_eq_zero_symm.mp c
  fin_cases r <;> fin_cases s <;> simp [pairColumn] <;> assumption

theorem pairs_orthonormal (h : GoodPairs J S L) : Orthonormal ℂ (pairColumn L) := by
  apply orthonormal_iff_ite.mpr
  rintro ⟨i,r⟩ ⟨j,s⟩
  rcases lt_trichotomy i j with e|e|e
  · rw [if_neg (fun k => e.ne (congrArg Prod.fst k)),pair_cross h i j e]
  · subst j
    exact pair_diagonal h i r s
  · rw [if_neg (fun k => e.ne' (congrArg Prod.fst k))]
    exact inner_eq_zero_symm.mp (pair_cross h j i e s r)

theorem pair_span (h : GoodPairs J S L) : span ℂ (Set.range (pairColumn L)) = S := by
  rw [←h.2.2]
  congr 1
  ext u
  simp only [Set.mem_range,Set.mem_setOf_eq,pairFlat,List.mem_flatMap,List.mem_cons,
    List.not_mem_nil,or_false]
  constructor
  · rintro ⟨⟨i,j⟩,rfl⟩
    refine ⟨L.get i,List.get_mem L i,?_⟩
    fin_cases j <;> simp [pairColumn]
  · rintro ⟨p,hp,he⟩
    obtain ⟨i,hi⟩ := List.mem_iff_get.mp hp
    subst p
    rcases he with e | e
    · exact ⟨(i,0),by simp [pairColumn,e]⟩
    · exact ⟨(i,1),by simp [pairColumn,e]⟩

theorem pair_dimension (h : GoodPairs J S L) : finrank ℂ S = L.length*2 := by
  rw [←pair_span h,finrank_span_eq_card (pairs_orthonormal h).linearIndependent]
  simp [Lines]

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.get_pair
#print axioms XuGap.MagneticGrid.pair_cross
#print axioms XuGap.MagneticGrid.pair_diagonal
#print axioms XuGap.MagneticGrid.pairs_orthonormal
#print axioms XuGap.MagneticGrid.pair_span
#print axioms XuGap.MagneticGrid.pair_dimension
