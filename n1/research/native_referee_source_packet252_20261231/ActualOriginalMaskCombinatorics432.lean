import Mathlib.Tactic
import Mathlib.Data.Finset.Lattice.Basic
noncomputable section
namespace ActualOriginalPair
variable {S : Type*} [DecidableEq S]
abbrev Mask (S : Type*) [DecidableEq S] :=
  {m : Finset S × Finset S // m.2 ⊆ m.1}
def addMask (X J : Finset S) (hJ : J ⊆ X) (m : Mask S) : Mask S :=
  ⟨(m.val.1 ∪ X,m.val.2 ∪ J),Finset.union_subset_union m.property hJ⟩
theorem addMask_inj {X J : Finset S} (hJ : J ⊆ X)
    {m n : Mask S} (hm : Disjoint m.val.1 X) (hn : Disjoint n.val.1 X)
    (h : addMask X J hJ m = addMask X J hJ n) : m = n := by
  apply Subtype.ext
  apply Prod.ext
  · have h' : m.val.1 ∪ X = n.val.1 ∪ X := congrArg (fun k : Mask S => k.val.1) h
    ext a
    by_cases ha : a ∈ X
    · have hm' : a ∉ m.val.1 := fun hh => Finset.disjoint_left.mp hm hh ha
      have hn' : a ∉ n.val.1 := fun hh => Finset.disjoint_left.mp hn hh ha
      simp only [hm',hn']
    · have eq := congrArg (fun R : Finset S => a ∈ R) h'
      simpa only [Finset.mem_union,ha,or_false] using Iff.of_eq eq
  · have h' : m.val.2 ∪ J = n.val.2 ∪ J := congrArg (fun k : Mask S => k.val.2) h
    ext a
    by_cases ha : a ∈ J
    · have hm' : a ∉ m.val.2 := fun hh =>
        Finset.disjoint_left.mp hm (m.property hh) (hJ ha)
      have hn' : a ∉ n.val.2 := fun hh =>
        Finset.disjoint_left.mp hn (n.property hh) (hJ ha)
      simp only [hm',hn']
    · have eq := congrArg (fun R : Finset S => a ∈ R) h'
      simpa only [Finset.mem_union,ha,or_false] using Iff.of_eq eq



variable [Fintype S]
  
theorem addMask_allowed (m : Mask S) (X Y K : Finset S) (hK : K ⊆ Y) :
    Disjoint m.val.1 Y ∧ Disjoint (addMask Y K hK m).val.1 X ↔
    Disjoint m.val.1 (Y ∪ X) ∧ Disjoint Y X := by
  change Disjoint m.val.1 Y ∧ Disjoint (m.val.1 ∪ Y) X ↔ _
  simp only [Finset.disjoint_union_left,Finset.disjoint_union_right]
  tauto
theorem addMask_merge (m : Mask S) (X J Y K : Finset S)
    (hJ : J ⊆ X) (hK : K ⊆ Y) :
    addMask X J hJ (addMask Y K hK m) =
      addMask (Y∪X) (K∪J) (Finset.union_subset_union hK hJ) m := by
  apply Subtype.ext
  apply Prod.ext <;> simp only [addMask,Finset.union_assoc]

end ActualOriginalPair
end
#print axioms ActualOriginalPair.addMask_inj
#print axioms ActualOriginalPair.addMask_allowed
#print axioms ActualOriginalPair.addMask_merge
