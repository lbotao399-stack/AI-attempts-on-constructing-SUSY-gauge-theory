import ActualOldOrdinaryRelaxedSelectorPhysicalReads432
import ActualOldSelectedCompleteReadUnion432

/-! Physical retained old ordinary selector guard receipt for
the SAME original selected window and actual branch record.
Fine raw and coarse held RAW guard links are separate; do not
mis-register a raw coarse W test as a repaired Ustar numeric
.coarse token. The fixed output-only final flag halo is not
included. Actual complete queried row rosters (also potential
rows and negative tests) remain a physical source receipt. -/
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1GaugeAdmissionU01
  XuGap.ActualPhysicalRowPriceBinding851 XuGap.ActualNativeCurvatureChord851
  XuGap.ActualSixPhysicalRows851 XuGap.ActualRepairReferenceCell851
open Step17Source.Occupied.HardTwo XuGap.Sprint19
noncomputable section
variable {n m:ℕ}[NeZero n][NeZero m]
variable {F B C K:Type}[Fintype F][Fintype B][Fintype C][Fintype K]
  [DecidableEq F][DecidableEq C]
variable (R:Input (n:=n)(m:=m)(F:=F)(B:=B)(C:=C)(K:=K))

/-- Original complete query lists for the actual selected
coefficient. Not merely the rows whose numeric entries are
nonzero or whose selector answers are positive at one chart. -/
structure ActualOldOrdinarySelectedGuardRoster432 where
  fineTests:Finset F
  coarseTests:Finset C
  directCarry:Finset C

variable (T:ActualOldOrdinarySelectedGuardRoster432 (F:=F)(C:=C))

def actualOldOrdinarySelectedFineGuard432:Finset (Link n):=
  T.fineTests.biUnion (actualOldFineSelectorReadLinks432 R)

def actualOldOrdinaryDirectCarryRead432(q:C):Finset (Link m):=
  {(R.cx q,R.cμ q),(advance (R.cx q) (R.cμ q),R.cν q),
   (advance (R.cx q) (R.cν q),R.cμ q),(R.cx q,R.cν q)}

def actualOldOrdinarySelectedCoarseGuard432:Finset (Link m):=
  T.coarseTests.biUnion (actualOldCoarseSelectorReadLinks432 R)∪
    T.directCarry.biUnion (actualOldOrdinaryDirectCarryRead432 R)

/-- All actual queried fine and coarse retained decisions and
direct coarse carry chords are unchanged by arbitrary
unqueried completion of the same raw U,V. No inference about
unqueried rows or locally repaired field equality. -/
theorem actualOldOrdinarySelectedGuard_local432(U':Config n)(V':Config m)
    (hU:∀e∈actualOldOrdinarySelectedFineGuard432 R T,U' e=R.U e)
    (hV:∀e∈actualOldOrdinarySelectedCoarseGuard432 R T,V' e=R.V e):
    let R':Input (n:=n)(m:=m)(F:=F)(B:=B)(C:=C)(K:=K):={R with U:=U',V:=V'}
    (∀p∈T.fineTests,R'.eval.mask p=R.eval.mask p)∧
    (∀p∈T.coarseTests,R'.eval.maskc p=R.eval.maskc p)∧
    (∀q∈T.directCarry,R'.coarseGroup q=R.coarseGroup q):=by
  dsimp only
  refine ⟨?_,?_,?_⟩
  · intro p hp
    exact actualOldFineSelectorMask_local432 R p U' (fun e he=>
      hU e (Finset.mem_biUnion.mpr ⟨p,hp,he⟩))
  · intro p hp
    exact actualOldCoarseSelectorMask_local432 R p V' (fun e he=>
      hV e (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨p,hp,he⟩)))
  · intro q hq
    have hRead:∀e∈actualOldOrdinaryDirectCarryRead432 R q,V' e=R.V e:=by
      intro e he
      exact hV e (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨q,hq,he⟩))
    unfold Input.coarseGroup plaquetteGroup
    change V' (R.cx q,R.cμ q)*V' (advance (R.cx q) (R.cμ q),R.cν q)*
      (V' (advance (R.cx q) (R.cν q),R.cμ q))⁻¹*(V' (R.cx q,R.cν q))⁻¹=_
    rw [hRead _ (by simp [actualOldOrdinaryDirectCarryRead432]),
      hRead _ (by simp [actualOldOrdinaryDirectCarryRead432]),
      hRead _ (by simp [actualOldOrdinaryDirectCarryRead432]),
      hRead _ (by simp [actualOldOrdinaryDirectCarryRead432])]

/-- Current physical guard is the union of the ACTUAL old
selector/curvature read roster and other actual raw/held
mandatory, seed, ratio, negative and window tests. Preserve
the coarse held category, never add it as a fine Used row. -/
def actualOldOrdinaryWithPhysicalFineGuard432 (rawOther:Finset (Link n)):Finset (Link n):=
  rawOther∪actualOldOrdinarySelectedFineGuard432 R T

def actualOldOrdinaryWithPhysicalCoarseGuard432 (coarseOther:Finset (Link m)):Finset (Link m):=
  coarseOther∪actualOldOrdinarySelectedCoarseGuard432 R T

/-- Attach this true raw selector read to the literal chosen
used Gaussian through the existing raw physical closure. -/
theorem actualOldOrdinaryFineGuard_used432
    {FineCell I:Type}[Fintype I][DecidableEq I]
    (reads:List (ActualOldPhysicalRead432 n m))
    (forest:ActualAuxiliaryForestPaths n)(CF:CellComplex (n:=n)(Cell:=FineCell))
    (rawOther:Finset (Link n))(w:Windows I (Link n×Fin 3))(Z:Finset I):
    actualOldComponentCoordinates432 w
      (ActualOldPhysicalRead432.fullRawSet reads forest CF rawOther) Z⊆
    actualOldComponentCoordinates432 w
      (ActualOldPhysicalRead432.fullRawSet reads forest CF
        (actualOldOrdinaryWithPhysicalFineGuard432 R T rawOther)) Z:=by
  apply actualOldComponentCoordinates_mono432 _ _ _ _ _ _ (Finset.Subset.refl _)
  exact actualOldPhysicalReadFullRawMono432 _ _ _ _ _ _ (fun _ h=>h)
    (Finset.subset_union_left)

/-- Every active physical coordinate located on a genuine fine
selector guard read belongs to the one complete declared used
coordinate set. Frozen/inactive links have no fake Z row;
their original held argument is still in the read roster. -/
theorem actualOldOrdinaryFineGuard_memUsed432
    {FineCell I:Type}[Fintype I][DecidableEq I]
    (reads:List (ActualOldPhysicalRead432 n m))
    (forest:ActualAuxiliaryForestPaths n)(CF:CellComplex (n:=n)(Cell:=FineCell))
    (rawOther:Finset (Link n))(w:Windows I (Link n×Fin 3))(Z:Finset I)
    (i:I)(hi:(w.loc i).1∈actualOldOrdinarySelectedFineGuard432 R T):
    i∈actualOldComponentCoordinates432 w
      (ActualOldPhysicalRead432.fullRawSet reads forest CF
        (actualOldOrdinaryWithPhysicalFineGuard432 R T rawOther)) Z:=by
  unfold actualOldComponentCoordinates432
  apply Finset.mem_union_left
  apply (actualOldUsedCoordinates_mem432 _ _ _).mpr
  unfold ActualOldPhysicalRead432.fullRawSet actualOldCompleteRawReadUnion432
    actualOldOrdinaryWithPhysicalFineGuard432
  exact Finset.mem_union_left _ (Finset.mem_union_left _
    (Finset.mem_union_right _ (Finset.mem_union_right _ hi)))

/-- Raw coarse guard retained separately in the literal held
coarse closure, not forced through the repaired coarse role. -/
theorem actualOldOrdinaryCoarseGuard_held432
    {CoarseCell:Type}(reads:List (ActualOldPhysicalRead432 n m))
    (L:ℕ)(CC:CellComplex (n:=m)(Cell:=CoarseCell))(coarseOther:Finset (Link m)):
    ActualOldPhysicalRead432.fullCoarseSet reads L CC coarseOther⊆
      ActualOldPhysicalRead432.fullCoarseSet reads L CC
        (actualOldOrdinaryWithPhysicalCoarseGuard432 R T coarseOther):=
  actualOldPhysicalReadFullCoarseMono432 _ _ _ _ _ _ (fun _ h=>h)
    (Finset.subset_union_left)

/-- Every genuine raw coarse selector/carry read is separately
held by the actual declared physical coarse set. -/
theorem actualOldOrdinaryCoarseGuard_memHeld432
    {CoarseCell:Type}(reads:List (ActualOldPhysicalRead432 n m))
    (L:ℕ)(CC:CellComplex (n:=m)(Cell:=CoarseCell))(coarseOther:Finset (Link m))
    (e:Link m)(he:e∈actualOldOrdinarySelectedCoarseGuard432 R T):
    e∈ActualOldPhysicalRead432.fullCoarseSet reads L CC
        (actualOldOrdinaryWithPhysicalCoarseGuard432 R T coarseOther):=by
  unfold ActualOldPhysicalRead432.fullCoarseSet actualOldOrdinaryWithPhysicalCoarseGuard432
  exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ he))

end
end Step17Source.Occupied.Marked
