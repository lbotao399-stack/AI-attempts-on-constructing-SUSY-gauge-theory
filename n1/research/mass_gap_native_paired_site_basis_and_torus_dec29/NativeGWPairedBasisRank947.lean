import XuGap.ActualU2QuaternionicBasis
import Mathlib.LinearAlgebra.Dimension.Constructions
namespace XuGap.NativeGWPairedBasisRank947
noncomputable section
open scoped InnerProductSpace
open XuGap.ActualU2QuaternionicBasis
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

def pairedColumn (L:List (E×E)) (j:Fin L.length×Fin 2):E :=
  if j.2=0 then (L.get j.1).1 else (L.get j.1).2
omit [FiniteDimensional ℂ E] in
theorem pairedColumn_inner (J:E→E) (S:Submodule ℂ E) (L:List (E×E))
    (hL:GoodPairs J S L) (i j:Fin L.length×Fin 2):
    ⟪pairedColumn L i,pairedColumn L j⟫_ℂ=if i=j then 1 else 0 := by
  rcases i with ⟨a,b⟩
  rcases j with ⟨c,d⟩
  by_cases he:a=c
  · subst c
    have hh:=hL.1 (L.get a) (List.get_mem _ _)
    have hz:=inner_eq_zero_symm.mp hh.2.2.2.2.2
    have h10:(1:Fin 2)≠0:=by decide
    have h01:(0:Fin 2)≠1:=by decide
    fin_cases b <;> fin_cases d
    · change ⟪pairedColumn L (a,0),pairedColumn L (a,0)⟫_ℂ=if (a,(0:Fin 2))=(a,0) then 1 else 0
      simp only [pairedColumn,if_pos rfl]
      exact hh.2.2.2.1
    · change ⟪pairedColumn L (a,0),pairedColumn L (a,1)⟫_ℂ=if (a,(0:Fin 2))=(a,1) then 1 else 0
      simp only [pairedColumn,if_pos rfl,if_neg h10,Prod.mk.injEq,true_and,h01,if_false]
      exact hh.2.2.2.2.2
    · change ⟪pairedColumn L (a,1),pairedColumn L (a,0)⟫_ℂ=if (a,(1:Fin 2))=(a,0) then 1 else 0
      simp only [pairedColumn,if_pos rfl,if_neg h10,Prod.mk.injEq,true_and,h10,if_false]
      exact hz
    · change ⟪pairedColumn L (a,1),pairedColumn L (a,1)⟫_ℂ=if (a,(1:Fin 2))=(a,1) then 1 else 0
      simp only [pairedColumn,if_pos rfl,if_neg h10]
      exact hh.2.2.2.2.1
  · have hcmp:a<c ∨ c<a:=lt_or_gt_of_ne he
    have hneq (b d:Fin 2):(a,b)≠(c,d):=fun h=>he (congrArg Prod.fst h)
    rw [if_neg (hneq b d)]
    rcases hcmp with hlt|hgt
    · have hh:=List.pairwise_iff_get.mp hL.2.1 a c hlt
      fin_cases b <;> fin_cases d
      · exact hh.1
      · exact hh.2.1
      · exact hh.2.2.1
      · exact hh.2.2.2
    · have hh:=List.pairwise_iff_get.mp hL.2.1 c a hgt
      fin_cases b <;> fin_cases d
      · exact inner_eq_zero_symm.mp hh.1
      · exact inner_eq_zero_symm.mp hh.2.2.1
      · exact inner_eq_zero_symm.mp hh.2.1
      · exact inner_eq_zero_symm.mp hh.2.2.2

omit [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] in
theorem pairedColumn_range (L:List (E×E)):
    Set.range (pairedColumn L)={u:E|u∈pairFlat L}:=by
  ext z
  constructor
  · rintro ⟨⟨a,b⟩,rfl⟩
    change pairedColumn L (a,b)∈pairFlat L
    unfold pairFlat
    apply List.mem_flatMap.mpr
    refine ⟨L.get a,List.get_mem _ _,?_⟩
    fin_cases b <;> simp [pairedColumn]
  · intro hz
    change z∈pairFlat L at hz
    unfold pairFlat at hz
    obtain ⟨x,hx,hz⟩:=List.mem_flatMap.mp hz
    obtain ⟨a,ha⟩:=List.mem_iff_get.mp hx
    subst x
    rcases List.mem_cons.mp hz with he|he
    · exact ⟨(a,0),by simpa [pairedColumn] using he.symm⟩
    · have he':z=(L.get a).2:=by simpa using he
      exact ⟨(a,1),by simp [pairedColumn,he']⟩

omit [FiniteDimensional ℂ E] in
theorem goodPairs_finrank (J:E→E) (S:Submodule ℂ E) (L:List (E×E))
    (hL:GoodPairs J S L):Module.finrank ℂ S=2*L.length:=by
  have ho:Orthonormal ℂ (pairedColumn L):=
    orthonormal_iff_ite.mpr (pairedColumn_inner J S L hL)
  rw [←hL.2.2,←pairedColumn_range,finrank_span_eq_card ho.linearIndependent]
  simp [Fintype.card_prod,Nat.mul_comm]

end
end XuGap.NativeGWPairedBasisRank947
#print axioms XuGap.NativeGWPairedBasisRank947.pairedColumn_inner
#print axioms XuGap.NativeGWPairedBasisRank947.pairedColumn_range
#print axioms XuGap.NativeGWPairedBasisRank947.goodPairs_finrank
