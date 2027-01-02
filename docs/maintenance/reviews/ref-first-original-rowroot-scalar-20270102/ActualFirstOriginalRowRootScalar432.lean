import ActualFirstOutputSclSelectedPath432
import ActualFirstScalarFailedRetainedOwner432
import ActualFirstScalarSelectedReadCompiler432

/-! Original Mixed §2 scalar unit matching bases both ell-square
arguments at their own actual raw gauge ROW ROOT.
Same physical law with this fitted scalar representation chosen
consistently; no silent replacement of a legacy canonical pair
fit. Native source candidate. -/
noncomputable section
namespace Step17Source.Occupied.Marked.OlderReferenceFirst
open Step17Source.Occupied.Marked Step17Source.Occupied.HardTwo
  Step17Source.Occupied.Reindex Step17Source.Occupied.Marked.VariableHistory
  Step17Source.Occupied.Marked.MeasuredOldOrdinaryHeld
open Paper.ActualAuthorGeneratedExteriorRead432 OriginalActualCompletePathMatrix948
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualPhysicalFlatSymbolEntry851
  XuGap.ActualNativeCurvatureChord851 XuGap.ActualRepairReferenceCell851
  XuGap.ActualGeneratedSeedGeometry851
open scoped BigOperators Matrix
variable {M:ℕ+}{CoarseCell:Type}
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable (step:ActualOrdinaryHistoryStep)(mesh:ActualFirstChildMeshFamily432 step)
variable (row:ActualOrdinaryRowConstants)(cutC:Paper.Lattice M)
variable (U:Config M.val)(gc:Site M.val→SU2)(CC:CellComplex (n:=M.val)(Cell:=CoarseCell))
  (aC:ℝ)(fitC:CoarseCell→Site M.val→SU2)
variable (v:ActualPhysicalRowScalars)
local notation "K"=>ActualOldOutputSclKey432 M
local notation "Ustar"=>actualOccupiedReferenceField U gc CC aC fitC
local notation "F"=>restrictActualRealMomentum (actualEllSymbol
  (actualDiagonalHistory [step]) row.σout row.cdout row.outRoot)

/-- Actual original unit direct+square, unmasked and on the
true repaired external Ustar. Both curvature arguments at
their actual row root. There is no raw selector in Jcl and
no canonical first-plaquette reanchor. -/
def actualFirstRowRootJclValue432 : K→ℂ
  | .inl (.inl (h,p))=>
    let V:=actualOldOrdinarySignedNativeField432 M cutC Ustar h
    (1/384:ℂ)*(row.cdout/2*
      ∑c:Fin 3,(faceK V p.1 (orderedFaceAxis p.2 0) (orderedFaceAxis p.2 1) c)^2:ℝ)
  | .inl (.inr (h,p,q,r))=>
    let V:=actualOldOrdinarySignedNativeField432 M cutC Ustar h
    (1/384:ℂ)*((∑c:Fin 3,actualOldNativeEllColumnValue432 F V p q c*
      actualOldNativeEllColumnValue432 F V p r c)/2:ℝ)
  | .inr _=>0

/-- Only actual Jcl NUMERICAL repaired route/endpoint reads,
not a repaired evaluation of the raw selector tests. All raw
selector and original auxiliary repair/owner tests remain in
their original separately registered complete source. -/
def actualFirstRowRootJclPhysicalReads432:K→Finset (Link M.val)
  | .inl (.inl (h,p))=>
      (actualOldNativeEllFaceRead432 p).image (actualOldOrdinarySignedNativeStored432 cutC h)
  | .inl (.inr (h,p,q,r))=>
      ((actualRouteReads p.1 (actualOldNativeEllColumnPath432 q)).toFinset∪
       actualOldNativeEllFaceRead432 (actualOldNativeEllColumnTarget432 p q)∪
       (actualRouteReads p.1 (actualOldNativeEllColumnPath432 r)).toFinset∪
       actualOldNativeEllFaceRead432 (actualOldNativeEllColumnTarget432 p r)).image
        (actualOldOrdinarySignedNativeStored432 cutC h)
  | .inr _=>∅

variable (X3:(ActualClassicalC3CoverKey432 M×ActualStationaryHChannel)→Finset (Paper.Lattice M))
variable (X4:(ActualClassicalC4CoverKey432 M×ActualStationaryHChannel)→Finset (Paper.Lattice M))

/-- Same exact original raw structural key and original output
root, both sides on the SAME fixed finite keep. Direct C3/C4
remain raw; no second independent scalar row. -/
def actualFirstRowRootScalarCorrection432 (uf:ℂ)(k:K):ℂ:=
  uf*(actualFirstOutputSclValue432 step mesh row cutC U v X3 X4 k-
    actualFirstRowRootJclValue432 step row cutC U gc CC aC fitC k)

variable (keep:Finset K)(weight:K→ℝ)(hw:∀k,0≤weight k)
def actualFirstRowRootScalarPath432(uf:ℂ):PathMatrix (Slot M) (Slot M) where
  Path i j:={k:keep//i=j∧actualFirstOutputSclRoot432 step mesh row cutC k.val=i}
  finite i j:=by classical infer_instance
  coef _ _ k:=actualFirstRowRootScalarCorrection432 step mesh row cutC U gc CC aC fitC v X3 X4 uf k.val
  weight _ _ k:=weight k.val
  weight_nonneg _ _ k:=hw k.val

variable {N:ℕ+}
local notation "Read"=>ActualOutputDecoratedRead N M
variable (rawRead:Link M.val→List Read)(repairRead:(Paper.Lattice M×Fin 4)→List Read)
variable (originalGuard:K→List Read)

/-- Actual RAW full read incl original selectors, plus actual
repaired numerical route and all its original repair queries
through the distinct original repairRead callback. All genuine
failed output Bad vertices joined before graph. -/
def actualFirstRowRootScalarRead432(k:K):List Read:=
  (actualFirstOutputSclPhysicalRead432 step mesh row cutC v X3 X4 k).toList.flatMap rawRead++
  (actualFirstRowRootJclPhysicalReads432 cutC k).toList.flatMap
    (fun e=>repairRead (siteEquiv M cutC e.1,e.2))++
  originalGuard k++
  [firstScalarSeedRead (firstFiniteScalarRawFailedSites U v cutC k)]

def actualFirstRowRootScalarRegistry432(uf:ℂ):
    ActualPathReadRegistry432
      (actualFirstRowRootScalarPath432 step mesh row cutC U gc CC aC fitC v X3 X4 keep weight hw uf) Read :=
  fun _ _ k=>actualFirstRowRootScalarRead432 step mesh row cutC U v X3 X4
    rawRead repairRead originalGuard k.val

def actualFirstRowRootCompleteScalar432 {Z:Type}
    (R Log:ActualHeldPathFamily Z (Slot M) (Slot M))(uf:ℂ):ActualHeldPathFamily Z (Slot M) (Slot M):=
  let A:=actualFirstRowRootScalarPath432 step mesh row cutC U gc CC aC fitC v X3 X4 keep weight hw uf
  actualHeldPathAdd432 (actualHeldPathAdd432 R Log) ⟨A,fun _=>A.coef⟩

end Step17Source.Occupied.Marked.OlderReferenceFirst
