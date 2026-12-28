import XuGap.ActualNativeFockBranchBound
namespace XuGap.ActualNativeFockSelection
noncomputable section
open scoped BigOperators
open XuGap.MagneticFock947 XuGap.ActualNativeFockWord XuGap.ActualNativeFockCount

structure SplitSlot (n:ℕ) where
  creator:Bool
  whole:Fin n→ℂ
  outside:Fin n→ℂ
  small:Fin n→ℂ

def originalAction {n:ℕ} (s:SplitSlot n):Bool×(Fin n→ℂ):=(s.creator,s.whole)

def splitBranches {n:ℕ} :List (SplitSlot n)→List (List (BranchSlot n))
  | []=>[[]]
  | s::w=>
      if s.creator then
        ((splitBranches w).map fun b=>⟨true,false,s.outside⟩::b)++
        ((splitBranches w).map fun b=>⟨true,true,s.small⟩::b)
      else (splitBranches w).map fun b=>⟨false,false,s.whole⟩::b

theorem createVec_add_exact {n:ℕ} (v w:Fin n→ℂ):
    createVec (v+w)=createVec v+createVec w:=by
  simp [createVec,add_smul,Finset.sum_add_distrib]

theorem splitBranches_length_le {n:ℕ} (w:List (SplitSlot n)):
    (splitBranches w).length≤2^w.length:=by
  induction w with
  | nil=>simp [splitBranches]
  | cons s w ih=>
      cases hs:s.creator <;> simp [splitBranches,hs,pow_succ] <;> omega

theorem map_sum_linear {n:ℕ} {ι:Type*} (A:Fock n→ₗ[ℂ] Fock n) (l:List ι)
    (f:ι→Fock n):
    A ((l.map f).sum)=(l.map fun i=>A (f i)).sum:=by
  induction l with
  | nil=>simp
  | cons a l ih=>simp [ih]

theorem splitBranches_exact {n:ℕ} (w:List (SplitSlot n))
    (h:∀ s∈w,s.creator=true→s.whole=s.outside+s.small) (f:Fock n):
    vectorWord (w.map originalAction) f=
      ((splitBranches w).map fun b=>vectorWord (b.map BranchSlot.action) f).sum:=by
  induction w with
  | nil=>simp [vectorWord,splitBranches]
  | cons s w ih=>
      have hh:=ih (fun t ht=>h t (List.mem_cons_of_mem _ ht))
      cases hs:s.creator
      · simp only [List.map_cons,originalAction,vectorWord,actVector,hs,if_false,splitBranches]
        rw [hh,map_sum_linear]
        simp [List.map_map,Function.comp_def,BranchSlot.action,vectorWord,actVector]
      · simp only [List.map_cons,originalAction,vectorWord,actVector,hs,if_true,splitBranches]
        rw [h s (List.mem_cons_self) hs,createVec_add_exact,LinearMap.add_apply,hh,map_sum_linear,map_sum_linear]
        simp [List.map_map,Function.comp_def,BranchSlot.action,vectorWord,actVector]

end
end XuGap.ActualNativeFockSelection
#print axioms XuGap.ActualNativeFockSelection.createVec_add_exact
#print axioms XuGap.ActualNativeFockSelection.splitBranches_length_le
#print axioms XuGap.ActualNativeFockSelection.map_sum_linear
#print axioms XuGap.ActualNativeFockSelection.splitBranches_exact
