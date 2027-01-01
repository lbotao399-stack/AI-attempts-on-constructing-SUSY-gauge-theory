import ActualOldOuterCompletedEvenRestoreOrder432
import ActualLemma11ComplexConnectedFlaggedRestore432

/-! Original SECOND graph (only after outer-completed Gamma).
True label bijection and physical site bijection transport
support X and assigned flag D. Numbered tuple positions and
their actual incompatibility edge set do not change.
No numerical read equality inferred from support. Source-only. -/
namespace Step17Source.Occupied.HardTwo
open XuGap.ActualFlaggedCorrectionOwner851
open scoped BigOperators
noncomputable section
variable {Site Label:Type}[DecidableEq Site][Fintype Label][DecidableEq Label]
variable (Γ Γ':Label→ActualIntegratedGasRecord (Site:=Site))
variable (s:Site≃Site)(e:Label≃Label)
variable (hX:∀l,(Γ' (e l)).X=(Γ l).X.map s.toEmbedding)
variable (hD:∀l,(Γ' (e l)).D=(Γ l).D.map s.toEmbedding)

theorem actualOldPhysicalDisjointMap432(A B:Finset Site):
    Disjoint (A.map s.toEmbedding) (B.map s.toEmbedding)↔Disjoint A B:=by
  constructor
  · intro h
    apply Finset.disjoint_left.mpr
    intro x hx hy
    exact (Finset.disjoint_left.mp h) (Finset.mem_map.mpr ⟨x,hx,rfl⟩)
      (Finset.mem_map.mpr ⟨x,hy,rfl⟩)
  · intro h
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨a,ha,he⟩:=Finset.mem_map.mp hx
    obtain ⟨b,hb,hf⟩:=Finset.mem_map.mp hy
    have hab:a=b:=s.injective (he.trans hf.symm)
    subst b
    exact (Finset.disjoint_left.mp h) ha hb

def actualOldRegularGasLabelRelabel432:ActualRegularGasLabel Γ≃ActualRegularGasLabel Γ' where
  toFun l:=⟨e l.val,by rw [hD,l.property,Finset.map_empty]⟩
  invFun l:=⟨e.symm l.val,by
    have he:=hD (e.symm l.val)
    rw [e.apply_symm_apply,l.property] at he
    exact Finset.map_eq_empty.mp he.symm⟩
  left_inv l:=Subtype.ext (e.symm_apply_apply l.val)
  right_inv l:=Subtype.ext (e.apply_symm_apply l.val)

def actualOldRegularTupleRelabel432(H:ℕ):ActualRegularOrderedTuple Γ H≃ActualRegularOrderedTuple Γ' H:=
  Equiv.sigmaCongrRight (fun k=>Equiv.piCongrRight (fun _=>actualOldRegularGasLabelRelabel432 Γ Γ' s e hD))

theorem actualOldRegularTupleSupportRelabel432{H:ℕ}(a:ActualRegularOrderedTuple Γ H):
    actualRegularTupleSupport Γ' (actualOldRegularTupleRelabel432 Γ Γ' s e hD H a)=
      (actualRegularTupleSupport Γ a).map s.toEmbedding:=by
  classical
  ext x
  simp only [actualRegularTupleSupport,Finset.mem_biUnion,Finset.mem_map,Finset.mem_univ,
    true_and,actualOldRegularTupleRelabel432,Equiv.sigmaCongrRight_apply]
  constructor
  · rintro ⟨i,hi⟩
    change x∈(Γ' (e (a.2 i).1)).X at hi
    rw [hX] at hi
    obtain ⟨y,hy,rfl⟩:=Finset.mem_map.mp hi
    exact ⟨y,⟨i,hy⟩,rfl⟩
  · rintro ⟨y,⟨i,hi⟩,rfl⟩
    refine ⟨i,?_⟩
    change s y∈(Γ' (e (a.2 i).1)).X
    rw [hX]
    exact Finset.mem_map.mpr ⟨y,hi,rfl⟩

theorem actualOldRegularTupleEdgesRelabel432{H:ℕ}(a:ActualRegularOrderedTuple Γ H):
    actualRegularTupleEdges Γ' (actualOldRegularTupleRelabel432 Γ Γ' s e hD H a)=
      actualRegularTupleEdges Γ a:=by
  classical
  ext q
  simp only [actualRegularTupleEdges,Finset.mem_filter,Finset.mem_univ,true_and]
  change q.1<q.2∧¬Disjoint (Γ' (e (a.2 q.1).1)).X (Γ' (e (a.2 q.2).1)).X↔_
  rw [hX,hX,actualOldPhysicalDisjointMap432]

theorem actualOldRegularTupleUrsellRelabel432{H:ℕ}(a:ActualRegularOrderedTuple Γ H):
    actualRegularTupleUrsell Γ' (actualOldRegularTupleRelabel432 Γ Γ' s e hD H a)=
      actualRegularTupleUrsell Γ a:=by
  unfold actualRegularTupleUrsell
  rw [actualOldRegularTupleEdgesRelabel432 Γ Γ' s e hX hD]

theorem actualOldSelectedFlaggedRosterRelabel432(F:Finset Label):
    actualSelectedFlaggedRoster Γ' (F.map e.toEmbedding)=
      (actualSelectedFlaggedRoster Γ F).map e.toEmbedding:=by
  classical
  ext z
  obtain ⟨l,rfl⟩:=e.surjective z
  simp [actualSelectedFlaggedRoster,hD,e.injective.eq_iff,
    Finset.map_eq_empty]

/-- Physical omission is a UNION-hit predicate on the actual
selected flagged labels, not a count of incident flags. -/
theorem actualOldOmittedRegularRelabel432{H:ℕ}(F:Finset Label)
    (a:ActualRegularOrderedTuple Γ H):
    actualOldRegularTupleRelabel432 Γ Γ' s e hD H a∈excludedLabels
      (fun f:actualSelectedFlaggedRoster Γ' (F.map e.toEmbedding)=>(Γ' f.1).X)
      (actualRegularTupleSupport Γ' (H:=H))↔
    a∈excludedLabels
      (fun f:actualSelectedFlaggedRoster Γ F=>(Γ f.1).X)
      (actualRegularTupleSupport Γ (H:=H)):=by
  classical
  simp only [excludedLabels,Finset.mem_filter,Finset.mem_univ,true_and]
  rw [actualOldRegularTupleSupportRelabel432 Γ Γ' s e hX hD,
    actualOldSelectedFlaggedRosterRelabel432 Γ Γ' s e hD F]
  constructor
  · rintro ⟨f,hf⟩
    obtain ⟨l,hl,he⟩:=Finset.mem_map.mp f.property
    refine ⟨⟨l,hl⟩,?_⟩
    rw [←actualOldPhysicalDisjointMap432 s]
    simpa [←he,hX] using hf
  · rintro ⟨f,hf⟩
    refine ⟨⟨e f.val,Finset.mem_map.mpr ⟨f.val,f.property,rfl⟩⟩,?_⟩
    rw [hX,actualOldPhysicalDisjointMap432]
    exact hf

end
end Step17Source.Occupied.HardTwo
