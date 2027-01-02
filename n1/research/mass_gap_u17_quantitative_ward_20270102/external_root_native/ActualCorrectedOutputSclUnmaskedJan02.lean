import ActualExplicitOutputRawUnitSclJan02
import B7ActualOldOutputRawUnitSclNumericalReadAgreement432
import B7ActualOldOutputSclUnmaskedSelectedPath432

/-! Same gauge-only Scl selected key and physical root, actual
unmasked short analytic value. This is never the raw long or
failed branch. Source-only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Reindex
open Step17Source.Occupied.Marked.VariableHistory
open Step17Source.Occupied.Marked.MeasuredOldOrdinaryHeld
open Paper.ActualAuthorGeneratedExteriorRead432 OriginalActualCompletePathMatrix948
open XuGap ActualFiniteSU2OverlapU01 ActualPhysicalFlatSymbolEntry851
  ActualNativeCanonicalLiftPath851 ActualNativeCurvatureChord851
  ActualNativeSignedRootedPredictor851 ActualPhysicalRowsBuild851
open scoped BigOperators Matrix
noncomputable section
variable {N M:ℕ+}{Read J:Type}[Fintype J][Nonempty J][DecidableEq J]
local instance : NeZero M.val := ⟨M.ne_zero⟩
variable (S:ActualExplicitClassicalGaugeCarrierJan02 N M Read J)
local notation "C"=>S.template.common
local notation "H"=>ActualFirstSignedChannel432
local notation "Face"=>RegisteredFace M.val
local notation "K"=>ActualOldOutputSclKey432 M
variable (meshes:ActualFlagshipBareRectangleMeshFamily432 C.gaugeStep)
variable (V:Config M.val)(v:ActualPhysicalRowScalars)
local notation "U"=>actualNativeFieldToPaper M C.cutC V
local notation "Fc"=>restrictActualRealMomentum (actualEllSymbol
  (actualOrdinaryPoleStep (actualOldDiagonalHistory432 C.gaugeHs) C.gaugeStep)
  C.row.σout C.row.cdout C.row.outRoot)

def actualCorrectedSclUnmaskedDirectJan02(h:H)(p:Face):ℝ:=
  let Uh:=actualOldOrdinarySignedNativeField432 M C.cutC V h
  let r:=chord (plaquetteGroup Uh p.1 (orderedFaceAxis p.2 0) (orderedFaceAxis p.2 1))
  C.row.cdout*r^2/2

def actualCorrectedSclUnmaskedPairJan02(h:H)(p:Face)(q q':ActualOldNativeEllColumn432):ℝ:=
  let Uh:=actualOldOrdinarySignedNativeField432 M C.cutC V h
  (∑d:Fin 3,actualOldNativeEllColumnValue432 Fc Uh p q d*
    actualOldNativeEllColumnValue432 Fc Uh p q' d)/2

def actualCorrectedSclUnmaskedValueJan02:K→ℂ
  | .inl (.inl (h,p))=>(1/384:ℂ)*(actualCorrectedSclUnmaskedDirectJan02 S V h p:ℂ)
  | .inl (.inr (h,p,q,q'))=>(1/384:ℂ)*(actualCorrectedSclUnmaskedPairJan02 S V h p q q':ℂ)
  | .inr (.inl k)=>actualOldPriorC3UnitValue432 (actualExplicitOutputSclC3RecordJan02 S meshes k) U
  | .inr (.inr k)=>actualOldPriorC4UnitValue432 (actualExplicitOutputSclC4RecordJan02 S meshes k) U

/-- Direct numerical based geometry of the SAME selected Scl
key, before its raw selector/flag tests. Keep repeated route
positions in the length list. Its raw physical read closure
is retained separately by the original source. -/
def actualCorrectedSclDirectNumericLinksJan02:K→List (Link M.val)
  | .inl (.inl (h,p))=>(actualOldNativeEllFaceRead432 p).toList.map
      (actualOldOrdinarySignedNativeStored432 C.cutC h)
  | .inl (.inr (h,p,q,q'))=>
      ((actualRouteReads p.1 (actualOldNativeEllColumnPath432 q))++
        (actualOldNativeEllFaceRead432 (actualOldNativeEllColumnTarget432 p q)).toList++
        (actualRouteReads p.1 (actualOldNativeEllColumnPath432 q'))++
        (actualOldNativeEllFaceRead432 (actualOldNativeEllColumnTarget432 p q')).toList).map
          (actualOldOrdinarySignedNativeStored432 C.cutC h)
  | .inr (.inl k)=>
      let R:=actualExplicitOutputSclC3RecordJan02 S meshes k
      ((List.ofFn (fun j:Fin 3=>actualStationaryBasedReads R.root
        (actualFirstHardFineTopBased432 (R.route j) (R.plane j)))).flatten).map
        (fun e=>((siteEquiv M C.cutC).symm e.1,e.2))
  | .inr (.inr k)=>
      let R:=actualExplicitOutputSclC4RecordJan02 S meshes k
      ((List.ofFn (fun j:Fin 4=>actualStationaryBasedReads R.root
        (actualFirstHardFineTopBased432 (R.route j) (R.plane j)))).flatten).map
        (fun e=>((siteEquiv M C.cutC).symm e.1,e.2))

/-- Fresh deterministic absolute weight from the exact numbered
scalar route list. This is only an analytic price, not a new
coefficient or a numerical support filter. Use the same chosen
weight in the raw/analytic bank and the master before selecting
the fresh physical fit. -/
def actualCorrectedSclDirectLengthJan02(k:K):ℕ:=
  C.gaugeStep.L*(actualCorrectedSclDirectNumericLinksJan02 S meshes k).length

def actualCorrectedSclDirectWeightJan02(a:ℝ)(k:K):ℝ:=
  Real.exp (a*actualCorrectedSclDirectLengthJan02 S meshes k)

theorem actualCorrectedSclDirectWeight_nonnegJan02(a:ℝ)(k:K):
    0≤actualCorrectedSclDirectWeightJan02 S meshes a k:=
  (Real.exp_pos _).le

variable (X3:(ActualClassicalC3CoverKey432 M×ActualStationaryHChannel)→Finset (Paper.Lattice M))
variable (X4:(ActualClassicalC4CoverKey432 M×ActualStationaryHChannel)→Finset (Paper.Lattice M))
variable (keep:Finset K)(weight:K→ℝ)(hw:∀k,0≤weight k)

/-- Keep actual original raw shape/weight/root exactly, not
a new finite Scl choice from the analytic field. -/
def actualCorrectedSclUnmaskedSelectedJan02:PathMatrix (Slot M) (Slot M):=
  {actualExplicitOutputSclSelectedPathJan02 S meshes V v X3 X4 keep weight hw with
    coef:=fun _ _ p=>actualCorrectedSclUnmaskedValueJan02 S meshes V p.val.val}

theorem actualCorrectedSclDirectIntactJan02(h:H)(p:Face)
    (hp:chord (plaquetteGroup (actualOldOrdinarySignedNativeField432 M C.cutC V h)
      p.1 (orderedFaceAxis p.2 0) (orderedFaceAxis p.2 1))≤v.tc):
    actualCorrectedSclUnmaskedDirectJan02 S V h p=
      actualExplicitOutputSclDirectJan02 S V v h p:=by
  simp [actualCorrectedSclUnmaskedDirectJan02,actualExplicitOutputSclDirectJan02,hp]

theorem actualCorrectedSclPairIntactJan02(h:H)(p:Face)(q q':ActualOldNativeEllColumn432)
    (hp:actualOldNativeEllKeep432 (actualOldOrdinarySignedNativeField432 M C.cutC V h)
      v.tc v.rsel p=true):
    actualCorrectedSclUnmaskedPairJan02 S V h p q q'=
      actualOldNativeEllPair432 Fc (actualOldOrdinarySignedNativeField432 M C.cutC V h)
        v.tc v.rsel p q q':=by
  simp [actualCorrectedSclUnmaskedPairJan02,actualOldNativeEllPair432,hp]

end
end Step17Source.Occupied.Marked
