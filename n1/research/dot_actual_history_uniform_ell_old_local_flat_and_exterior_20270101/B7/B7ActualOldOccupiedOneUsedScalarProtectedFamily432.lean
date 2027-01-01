import B7ActualOldOccupiedOneUsedGraphProtectedFamily432
import B7ActualOldOutputSclUnmaskedSelectedPath432

/-! Direct actual occupied scalar post family on the SAME
one-Used chart and actual raw output unit source. R/J/
compression Log/Scl/Iin actual fixed keeps and weights retained,
short path uses actual unmasked Scl in actual filled axial
coarse field. No arbitrary numeric scalar callback. Source-only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Reindex
open Step17Source.Occupied.Marked.MeasuredOldOrdinaryHeld
open Paper.ActualAuthorGeneratedExteriorRead432 OriginalActualCompletePathMatrix948
open XuGap XuGap.Sprint19 ActualFiniteSU2OverlapU01
  ActualPhysicalRowsBuild851
noncomputable section
variable {N M:ℕ+}{Read J I R:Type}[Fintype J][Nonempty J][DecidableEq J]
  [Fintype I][DecidableEq I][Fintype R]
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable (A:ActualOrdinaryHeldPhysicalCoordinates N I R)
variable (S:ActualOldWilsonMeasuredSharedRowState432 N M Read J)
local notation "C"=>S.source.measured.template.common
local notation "m"=>S.source.measured
local notation "Gin"=>actualOldMeasuredPhysicalStationaryCopy432 C.Gin
local notation "Gout"=>actualOldMeasuredPhysicalStationaryCopy432
    (m.template.measuredGraphData m.incOut)
variable (V:Config M.val)(Vs:(A.used→ℝ)→Config N.val)(Us:Config M.val)
variable (d0:ℝ)(χ:ℝ→ℝ)(readVs:(Paper.Lattice N×Fin 4)→List Read)(ω:ℂ)
local notation "p" => actualOldOccupiedPostSameRHSLocated432 A C.spinStep C.cutF C.cutC Vs Us d0 χ C.forest
local notation "raw" z=>actualNativeFieldToPaper N C.cutF (A.rawNative z)
local notation "B" z=>actualOldOccupiedSymHeldFromLocated432 C.spinHs C.spinStep C.cutF C.cutC C.η C.K C.a
  C.readX readVs C.readC Gin Gout (raw z) (p z) ω
local notation "B0"=>fun z=>actualOldSymHeldLegacyCarrier432 (B z)
variable (keepRi:Finset (ActualFirstStationaryScalarRootKey m.incIn))
variable (keepJi:Finset (ActualFirstStationaryUnitRootKey N))
variable (keepRo:Finset (ActualFirstStationaryScalarRootKey m.incOut))
variable (keepJo:Finset (ActualFirstStationaryUnitRootKey M))
variable (keepLog:∀z,Finset (ActualOrdinaryCompressionLogKey (B0 z)))
variable (meshes:ActualFlagshipBareRectangleMeshFamily432 C.gaugeStep)
variable (v:ActualPhysicalRowScalars)
variable (X3:ActualClassicalC3CoverKey432 M×ActualStationaryHChannel→Finset (Paper.Lattice M))
variable (X4:ActualClassicalC4CoverKey432 M×ActualStationaryHChannel→Finset (Paper.Lattice M))
variable (SclKeep:Finset (ActualOldOutputSclKey432 M))
variable (SclWeight:ActualOldOutputSclKey432 M→ℝ)(hw:∀k,0≤SclWeight k)
local notation "Scl0"=>actualOldOutputSclSelectedPath432 S meshes V v X3 X4
  SclKeep SclWeight hw
local notation "Scl" =>fun (_:A.used→ℝ)=>Scl0
local notation "P" z=>actualOldCumulativeScalarSelectedBank432 B0 C.spinStep C.cutF C.cutC
  C.gaugeHs m.gaugeOut m.σin m.σout m.incIn m.Rin m.incOut m.Rout C.a m.lo m.hi
  keepRi keepJi keepRo keepJo keepLog Scl z

variable (rX:∀z,ActualStationaryLink N→List Read)
variable (rUs:∀z,ActualStationaryLink M→List Read)
variable (rCl:∀z i j,(Scl z).Path i j→List Read)
variable (idS:ActualOldScalarHeldLabelIdentity432 B0 0 C.spinStep C.cutF C.cutC
  C.gaugeHs m.gaugeOut m.σin m.σout m.incIn m.Rin m.incOut m.Rout C.a m.lo m.hi
  keepRi keepJi keepRo keepJo keepLog Scl rX rUs rCl)
local notation "SL"=>actualOldCumulativeScalarHeldFamily432 B0 0 C.spinStep C.cutF C.cutC
  C.gaugeHs m.gaugeOut m.σin m.σout m.incIn m.Rin m.incOut m.Rout C.a m.lo m.hi
  keepRi keepJi keepRo keepJo keepLog Scl rX rUs rCl idS
variable (reg:∀i j,(SL.shape.Path i j)→ActualOldOccupiedPostPhysicalGeometry432 N M)
variable (χout:ℝ→ℝ)(rout tIn:ℝ)(χhard:Link N.val→ℝ→ℝ)

/-- Raw current rooted scalar at any actual trial wave:
the original chosen root/contour key, transported without
reselecting finite labels. -/
def actualOldOccupiedOneUsedScalarRawAt432
    (wave:ℂ)(z:A.used→ℝ)(i j:Slot M)(q:SL.shape.Path i j):ℂ:=
  actualOldOccupiedPostScalarAt432 C.spinHs C.spinStep C.cutF C.cutC C.η C.K C.a
    C.readX readVs C.readC Gin Gout (raw z) (p z) (p z) rfl rfl ω wave (keepLog z)
    C.gaugeHs m.gaugeOut m.σin m.σout m.incIn m.Rin m.incOut m.Rout m.lo m.hi
    keepRi keepJi keepRo keepJo Scl0 Scl0 (fun _ _=>Equiv.refl _) i j (idS.shape z i j q)

/-- Short current rooted scalar with exact original axial
numerical fill and literal current unmasked physical Scl.
Only actual live protected short branch uses this value. -/
def actualOldOccupiedOneUsedScalarShortAt432
    (wave:ℂ)(z:A.used→ℝ)(i j:Slot M)(q:SL.shape.Path i j)
    (hF:(p z).cutX=(actualOldOccupiedAxialLocated432 (reg i j q).hull C.spinStep.L V
      (actualOldOccupiedHeldFineLogVector432 A z) C.cutF C.cutC).cutX)
    (hC:(p z).cutC=(actualOldOccupiedAxialLocated432 (reg i j q).hull C.spinStep.L V
      (actualOldOccupiedHeldFineLogVector432 A z) C.cutF C.cutC).cutC):ℂ:=
  let h:=(reg i j q).hull
  let pA:=actualOldOccupiedAxialLocated432 h C.spinStep.L V
    (actualOldOccupiedHeldFineLogVector432 A z) C.cutF C.cutC
  let SclA:=actualOldOutputSclUnmaskedSelectedPath432 S meshes
    (actualOldOccupiedAxialFilledCoarse432 h V) v X3 X4 SclKeep SclWeight hw
  actualOldOccupiedPostScalarAt432 C.spinHs C.spinStep C.cutF C.cutC C.η C.K C.a
    C.readX readVs C.readC Gin Gout (raw z) (p z) pA hF hC ω wave (keepLog z)
    C.gaugeHs m.gaugeOut m.σin m.σout m.incIn m.Rin m.incOut m.Rout m.lo m.hi
    keepRi keepJi keepRo keepJo Scl0 SclA (fun _ _=>Equiv.refl _) i j (idS.shape z i j q)

variable (hF:∀z i j q,(p z).cutX=(actualOldOccupiedAxialLocated432 (reg i j q).hull C.spinStep.L V
      (actualOldOccupiedHeldFineLogVector432 A z) C.cutF C.cutC).cutX)
variable (hC:∀z i j q,(p z).cutC=(actualOldOccupiedAxialLocated432 (reg i j q).hull C.spinStep.L V
      (actualOldOccupiedHeldFineLogVector432 A z) C.cutF C.cutC).cutC)

def actualOldOccupiedOneUsedScalarProtected432
    (wave:ℂ)(z:A.used→ℝ)(i j:Slot M)(q:SL.shape.Path i j):ℂ:=
  let P:=reg i j q
  actualOldOccupiedPostScalarProtected432 (actualOldOccupiedPostBranch432 P.cut P.len P.remote)
    (actualOldOccupiedPostHeldOuter432 A C.spinStep.L V P χout rout z)
    (actualOldOccupiedPostHeldHard432 A P χhard z)
    (actualOldOccupiedPostHeldRawGood432 A P tIn z)
    (actualOldOccupiedOneUsedScalarRawAt432 A S V Vs Us d0 χ readVs ω keepRi keepJi
      keepRo keepJo keepLog meshes v X3 X4 SclKeep SclWeight hw rX rUs rCl idS wave z i j q)
    (actualOldOccupiedOneUsedScalarShortAt432 A S V Vs Us d0 χ readVs ω keepRi keepJi
      keepRo keepJo keepLog meshes v X3 X4 SclKeep SclWeight hw rX rUs rCl idS reg wave z i j q
      (hF z i j q) (hC z i j q))

/-- Same selected SL shape and original factorial count;
this numerical coefficient replaces the naked predecessor,
not multiplying another scalar weight into it. -/
def actualOldOccupiedOneUsedScalarProtectedFamily432:
    ActualHeldPathFamily (A.used→ℝ) (Slot M) (Slot M):=
  {shape:=SL.shape
   coeff:=actualOldOccupiedOneUsedScalarProtected432 A S V Vs Us d0 χ readVs ω
      keepRi keepJi keepRo keepJo keepLog meshes v X3 X4 SclKeep SclWeight hw rX rUs rCl
      idS reg χout rout tIn χhard hF hC ω}

end
end Step17Source.Occupied.Marked
