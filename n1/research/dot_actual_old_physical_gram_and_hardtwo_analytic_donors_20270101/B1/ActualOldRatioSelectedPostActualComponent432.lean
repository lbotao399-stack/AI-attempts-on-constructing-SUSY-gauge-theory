import ActualOldRatioSelectedPostCopyProduct432
import ActualOldSelectedComponentInheritedRoleProjection432
import ActualLemma11SameLawComponentFactor432

/-! Actual complete selected numbered component order. The two
true corresponding components have exactly the same numbered
incoming copies iff their original incoming-copy membership
tests match. This gives a permutation of the actual post copy
list and pays all graph/scalar factors once. Source only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualGeneratedSeedGeometry851
open OriginalActualCompletePathMatrix948
open scoped BigOperators
noncomputable section
variable {G:Type}[Fintype G][LinearOrder G][DecidableEq G]
variable [LinearOrder (EndLabel G)]
variable (D SLog:PathMatrix G G)
variable {Old Seed K Optional:Type}[Fintype Old][DecidableEq Old]
  [DecidableEq Seed][DecidableEq K][DecidableEq Optional]
local instance:Fintype (ActualPostGraphKey D):=by
  letI:∀p q:G,Fintype (D.Path p q):=D.finite
  infer_instance
local instance:Fintype (ActualClosedScalarKey SLog):=by
  letI:∀p:G,Fintype (SLog.Path p p):=fun p=>SLog.finite p p
  infer_instance
local instance:DecidableEq (ActualPostGraphKey D):=Classical.decEq _
local instance:DecidableEq (ActualClosedScalarKey SLog):=Classical.decEq _
variable (mult:ActualStageExponentKey D SLog Old→ℕ)
local notation "Copy"=>ActualIncomingRegularCopy mult
variable (N M:ℕ+)(L:ℕ)(cut:Paper.Lattice N)
variable (B:Finset Seed)(Ks:Finset K)(O:Finset Optional)
local notation "Bank"=>actualOccupiedSelectedBank mult B Ks O
local notation "Key"=>ActualSelectedGasKey Bank
variable (Read:Key→ActualOutputDecoratedRead N M)
variable (c:ActualPhysicalComponent N M L cut Bank Read)
variable (Q:ActualOldOrderedComponentKeys432 D SLog mult B Ks O N M L cut Read c)

theorem actualOldRatioPostCopySomeIff432(i:Key)(p:Copy):
    actualOldRatioPostNumberedCopy432 D SLog mult B Ks O i=some p↔
      i=actualIncomingCopyKey mult B Ks O p.1 p.2:=by
  rcases i with ⟨i,hi⟩
  rcases i with b|(k|(q|j)) <;> simp [actualOldRatioPostNumberedCopy432,actualIncomingCopyKey]

theorem actualOldRatioPostActualCopyMem432(p:Copy):
    p∈Q.keys.filterMap (actualOldRatioPostNumberedCopy432 D SLog mult B Ks O)↔
      actualPhysicalComponentOf N M L cut Bank Read
        (actualIncomingCopyKey mult B Ks O p.1 p.2)=c:=by
  classical
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨i,hi,hp⟩
    rw [(actualOldRatioPostCopySomeIff432 D SLog mult B Ks O i p).mp hp] at hi
    exact actualVertexMemberComponent N M L cut Bank Read c _ ((Q.exact _).mp hi)
  · intro h
    refine ⟨actualIncomingCopyKey mult B Ks O p.1 p.2,?_,?_⟩
    · apply (Q.exact _).mpr
      rw [←h]
      exact (actualSelectedGasComponent_mem N M L cut Bank Read _ _).mpr
        (SimpleGraph.Reachable.refl _)
    · exact (actualOldRatioPostCopySomeIff432 D SLog mult B Ks O _ p).mpr rfl

theorem actualOldRatioPostActualCopyNodup432:
    (Q.keys.filterMap (actualOldRatioPostNumberedCopy432 D SLog mult B Ks O)).Nodup:=by
  apply Q.nodup.filterMap
  intro i j p hp hq
  exact ((actualOldRatioPostCopySomeIff432 D SLog mult B Ks O i p).mp hp).trans
    ((actualOldRatioPostCopySomeIff432 D SLog mult B Ks O j p).mp hq).symm

variable (O':Finset Optional)
local notation "Bank'"=>actualOccupiedSelectedBank mult B Ks O'
variable (Read':ActualSelectedGasKey Bank'→ActualOutputDecoratedRead N M)
variable (c':ActualPhysicalComponent N M L cut Bank' Read')
variable (Q':ActualOldOrderedComponentKeys432 D SLog mult B Ks O' N M L cut Read' c')

theorem actualOldRatioPostActualCopiesPerm432
    (hCopy:∀e,∀i:Fin(mult e),
      (actualPhysicalComponentOf N M L cut Bank Read
        (actualIncomingCopyKey mult B Ks O e i)=c)↔
      (actualPhysicalComponentOf N M L cut Bank' Read'
        (actualIncomingCopyKey mult B Ks O' e i)=c')):
    (Q.keys.filterMap (actualOldRatioPostNumberedCopy432 D SLog mult B Ks O)).Perm
      (Q'.keys.filterMap (actualOldRatioPostNumberedCopy432 D SLog mult B Ks O')):=by
  apply List.perm_ext_iff_of_nodup
    (actualOldRatioPostActualCopyNodup432 D SLog mult N M L cut B Ks O Read c Q)
    (actualOldRatioPostActualCopyNodup432 D SLog mult N M L cut B Ks O' Read' c' Q')
  intro p
  rw [actualOldRatioPostActualCopyMem432,actualOldRatioPostActualCopyMem432]
  exact hCopy p.1 p.2

theorem actualOldRatioPostActualComponentProductEq432(h:ℝ)
    (hCopy:∀e,∀i:Fin(mult e),
      (actualPhysicalComponentOf N M L cut Bank Read
        (actualIncomingCopyKey mult B Ks O e i)=c)↔
      (actualPhysicalComponentOf N M L cut Bank' Read'
        (actualIncomingCopyKey mult B Ks O' e i)=c')):
    (Q.keys.map (actualSelectedPostWickOccurrence D SLog mult B Ks O h)).prod=
      (Q'.keys.map (actualSelectedPostWickOccurrence D SLog mult B Ks O' h)).prod:=
  actualOldRatioPostSameNumberedCopies432 D SLog mult B Ks O O' h Q.keys Q'.keys
    (actualOldRatioPostActualCopiesPerm432 D SLog mult N M L cut B Ks O Read c Q
      O' Read' c' Q' hCopy)

end
end Step17Source.Occupied.Marked
