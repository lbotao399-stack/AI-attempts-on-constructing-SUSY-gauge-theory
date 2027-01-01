import XuGap.OriginalMarkedComplexMarginal944

/-! Literal union of two actual used physical coordinate lists
for SAME unmarked selected Gaussian. Complement split exact;
nested covariance compression not inverse submatrix. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Matrix MeasureTheory XuGap
open scoped BigOperators Matrix
variable {G:Type}[Fintype G][DecidableEq G]

def actualProductsUsedUnion432 (A B:Finset G):Finset G:=A∪B

def actualProductsUsedEmbedA432 (A B:Finset G):
    A↪actualProductsUsedUnion432 A B:=
  ⟨fun x=>⟨x.val,Finset.mem_union_left _ x.property⟩,
    fun _ _ h=>Subtype.ext (congrArg Subtype.val h)⟩

def actualProductsUsedEmbedB432 (A B:Finset G):
    B↪actualProductsUsedUnion432 A B:=
  ⟨fun x=>⟨x.val,Finset.mem_union_right _ x.property⟩,
    fun _ _ h=>Subtype.ext (congrArg Subtype.val h)⟩

def actualProductsUsedUnionFull432 (A B:Finset G):
    actualProductsUsedUnion432 A B↪G:=⟨Subtype.val,Subtype.val_injective⟩

def actualProductsUsedUnionComplementA432 (A B:Finset G):Finset G:=
  actualProductsUsedUnion432 A B \ A

def actualProductsUsedUnionSplitA432 (A B:Finset G):
    A⊕actualProductsUsedUnionComplementA432 A B ≃
      actualProductsUsedUnion432 A B:=by
  classical
  apply Equiv.ofBijective
    (Sum.elim (actualProductsUsedEmbedA432 A B)
      (fun x:actualProductsUsedUnionComplementA432 A B=>
        ⟨x.val,(Finset.mem_sdiff.mp x.property).1⟩))
  constructor
  · intro x y h
    cases x with
    | inl x=>
      cases y with
      | inl y=>exact congrArg Sum.inl ((actualProductsUsedEmbedA432 A B).injective h)
      | inr y=>
        have he:x.val=y.val:=congrArg Subtype.val h
        exact False.elim ((Finset.mem_sdiff.mp y.property).2 (he ▸ x.property))
    | inr x=>
      cases y with
      | inl y=>
        have he:x.val=y.val:=congrArg Subtype.val h
        exact False.elim ((Finset.mem_sdiff.mp x.property).2 (he.symm ▸ y.property))
      | inr y=>exact congrArg Sum.inr (Subtype.ext (congrArg Subtype.val h))
  · intro x
    by_cases hx:x.val∈A
    · exact ⟨Sum.inl ⟨x.val,hx⟩,Subtype.ext rfl⟩
    · exact ⟨Sum.inr ⟨x.val,Finset.mem_sdiff.mpr ⟨x.property,hx⟩⟩,Subtype.ext rfl⟩

theorem actualProductsUsedNestedCovA432 (C:Matrix G G ℝ)(A B:Finset G):
    (C.submatrix (actualProductsUsedUnionFull432 A B) (actualProductsUsedUnionFull432 A B)).submatrix
      (actualProductsUsedEmbedA432 A B) (actualProductsUsedEmbedA432 A B)=
      C.submatrix (fun i:A=>i.val) (fun i:A=>i.val):=by rfl

theorem actualProductsUsedNestedCovB432 (C:Matrix G G ℝ)(A B:Finset G):
    (C.submatrix (actualProductsUsedUnionFull432 A B) (actualProductsUsedUnionFull432 A B)).submatrix
      (actualProductsUsedEmbedB432 A B) (actualProductsUsedEmbedB432 A B)=
      C.submatrix (fun i:B=>i.val) (fun i:B=>i.val):=by rfl

theorem actualProductsUsedUnionCovPD432 (C:Matrix G G ℝ)(hC:C.PosDef)(A B:Finset G):
    (C.submatrix (actualProductsUsedUnionFull432 A B) (actualProductsUsedUnionFull432 A B)).PosDef:=
  hC.submatrix (actualProductsUsedUnionFull432 A B).injective

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualProductsUsedUnionSplitA432
#print axioms Step17Source.Occupied.Marked.actualProductsUsedNestedCovA432
