import B7ActualOldOutputRawUnitSclSelectedPath432

/-! Original short analytic occupied uf Scl compensation.
Same physical output stage/history, same original Scl key,
root, selected keep and cover weight. Remove ONLY the actual
direct clipping/kept-row Boolean and canonical C3/C4 good
mask inside the original protected analytic branch. Raw/failed
and long retain the original existing clipped source. No β
or C2/noise. Source-only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Reindex
open Step17Source.Occupied.Marked.VariableHistory
open Step17Source.Occupied.Marked.MeasuredOldOrdinaryHeld
open Paper.ActualAuthorGeneratedExteriorRead432 OriginalActualCompletePathMatrix948
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualPhysicalFlatSymbolEntry851
  XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualNativeCurvatureChord851
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualPhysicalRowsBuild851
open scoped BigOperators Matrix
noncomputable section
variable {N M:ℕ+}{Read J:Type}[Fintype J][Nonempty J][DecidableEq J]
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable (S:ActualOldWilsonMeasuredSharedRowState432 N M Read J)
local notation "C"=>S.source.measured.template.common
local notation "H"=>ActualFirstSignedChannel432
local notation "Face"=>RegisteredFace M.val
local notation "K"=>ActualOldOutputSclKey432 M
variable (meshes:ActualFlagshipBareRectangleMeshFamily432 C.gaugeStep)
variable (V:Config M.val)(v:ActualPhysicalRowScalars)
local notation "U"=>actualNativeFieldToPaper M C.cutC V
local notation "Fc"=>restrictActualRealMomentum (actualEllSymbol
  (actualOrdinaryPoleStep (actualOldDiagonalHistory432 C.gaugeHs) C.gaugeStep)
  C.row.σout C.row.cdout C.row.outRoot)

def actualOldOutputSclDirectUnmasked432(h:H)(p:Face):ℝ:=
  let Uh:=actualOldOrdinarySignedNativeField432 M C.cutC V h
  let r:=chord (plaquetteGroup Uh p.1 (orderedFaceAxis p.2 0) (orderedFaceAxis p.2 1))
  C.row.cdout*r^2/2

def actualOldOutputSclPairUnmasked432(h:H)(p:Face)(q q':ActualOldNativeEllColumn432):ℝ:=
  let Uh:=actualOldOrdinarySignedNativeField432 M C.cutC V h
  (∑d:Fin 3,actualOldNativeEllColumnValue432 Fc Uh p q d*
    actualOldNativeEllColumnValue432 Fc Uh p q' d)/2

/-- Literal same grouped color generators, without the
actual Boolean mask only for the genuine short germ. -/
def actualOldOutputSclUnmaskedValue432:K→ℂ
  | .inl (.inl (h,p))=>(1/384:ℂ)*(actualOldOutputSclDirectUnmasked432 S V h p:ℂ)
  | .inl (.inr (h,p,q,q'))=>(1/384:ℂ)*(actualOldOutputSclPairUnmasked432 S V h p q q':ℂ)
  | .inr (.inl k)=>actualOldPriorC3UnitValue432 (actualOldOutputSclC3Record432 S meshes k) U
  | .inr (.inr k)=>actualOldPriorC4UnitValue432 (actualOldOutputSclC4Record432 S meshes k) U

variable (X3:(ActualClassicalC3CoverKey432 M×ActualStationaryHChannel)→Finset (Paper.Lattice M))
variable (X4:(ActualClassicalC4CoverKey432 M×ActualStationaryHChannel)→Finset (Paper.Lattice M))
variable (keep:Finset K)(weight:K→ℝ)(hw:∀k,0≤weight k)

/-- Existing actual scalar label type and root, including each
actual signed physical cover record and every retained pair.
The original raw read registry is retained before graph even
though its Boolean selection is absent in the analytic value. -/
def actualOldOutputSclUnmaskedSelectedPath432:PathMatrix (Slot M) (Slot M):=
  {actualOldOutputSclSelectedPath432 S meshes V v X3 X4 keep weight hw with
    coef:=fun _ _ p=>actualOldOutputSclUnmaskedValue432 S meshes V p.val.val}

theorem actualOldOutputSclUnmaskedDirectIntact432(h:H)(p:Face)
    (hp:chord (plaquetteGroup (actualOldOrdinarySignedNativeField432 M C.cutC V h)
      p.1 (orderedFaceAxis p.2 0) (orderedFaceAxis p.2 1))≤v.tc):
    actualOldOutputSclDirectUnmasked432 S V h p=
      actualOldOutputSclDirect432 S V v h p:=by
  simp [actualOldOutputSclDirectUnmasked432,actualOldOutputSclDirect432,hp]

theorem actualOldOutputSclUnmaskedPairIntact432(h:H)(p:Face)(q q':ActualOldNativeEllColumn432)
    (hp:actualOldNativeEllKeep432 (actualOldOrdinarySignedNativeField432 M C.cutC V h)
      v.tc v.rsel p=true):
    actualOldOutputSclPairUnmasked432 S V h p q q'=
      actualOldNativeEllPair432 Fc (actualOldOrdinarySignedNativeField432 M C.cutC V h)
        v.tc v.rsel p q q':=by
  simp [actualOldOutputSclPairUnmasked432,actualOldNativeEllPair432,hp]

end
end Step17Source.Occupied.Marked
