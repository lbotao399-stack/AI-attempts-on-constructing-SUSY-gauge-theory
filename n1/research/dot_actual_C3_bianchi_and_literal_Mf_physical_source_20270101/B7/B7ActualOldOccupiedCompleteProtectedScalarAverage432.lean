import B7ActualOldOccupiedCompleteProtectedGraphAverage432

/-! Complete actual global H scalar protected channels on
the SAME original direct RHS one-Used A. Literal old measured
R/J/contour/Scl/Iin source and actual fixed complete contour
keep for each transformed channel; common orbit geometry
and pregraph physical source, one original scalar root.
Source-only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Reindex
open Step17Source.Occupied.Marked.MeasuredOldOrdinaryHeld
open Paper.ActualAuthorGeneratedExteriorRead432 OriginalActualCompletePathMatrix948
open XuGap XuGap.Sprint19 ActualFiniteSU2OverlapU01 ActualPhysicalRowsBuild851
noncomputable section
variable {N M:ℕ+}{Read J I R Key:Type}[Fintype J][Nonempty J][DecidableEq J]
  [Fintype I][DecidableEq I][Fintype R]
variable (A:ActualOrdinaryHeldPhysicalCoordinates N I R)
variable (S:ActualOldWilsonMeasuredSharedRowState432 N M Read J)
local notation "C"=>S.source.measured.template.common
local notation "m"=>S.source.measured
local notation "Gin"=>actualOldMeasuredPhysicalStationaryCopy432 C.Gin
local notation "Gout"=>actualOldMeasuredPhysicalStationaryCopy432 (m.template.measuredGraphData m.incOut)
variable (V:Config M.val)(Vs:(A.used→ℝ)→Config N.val)(Us:Config M.val)
variable (d0:ℝ)(χ:ℝ→ℝ)(readVs:(Paper.Lattice N×Fin 4)→List Read)(ω0:ℂ)
local notation "s"=>C.spinStep
local notation "p"=>actualOldOccupiedPostSameRHSLocated432 A s C.cutF C.cutC Vs Us d0 χ C.forest
local notation "tf" h=>actualOldOccupiedFineRootTranslation432 (N:=N) s (0:Paper.Lattice M) h
local notation "tc" h=>actualOldProtectedPostRootTranslation432 (0:Paper.Lattice M) h
local notation "rX"=>C.readX∘actualCenteredFineRead N s.L C.cutF
local notation "rVs"=>readVs∘actualCenteredFineRead N s.L C.cutF
local notation "rC"=>C.readC∘actualCenteredCoarseRead M C.cutC
local notation "pH" h=>actualOldOccupiedPullLocated432 s (0:Paper.Lattice M) h (p 0)
local notation "raw"=>actualNativeFieldToPaper N C.cutF (A.rawNative 0)
local notation "B" h=>actualOldSymHeldLegacyCarrier432
  (actualOldOccupiedHeldCenteredRead432 C.spinHs s C.η C.K C.a
    (rX∘actualStationaryHPositiveRead h (tf h))
    (rVs∘actualStationaryHPositiveRead h (tf h))
    (rC∘actualStationaryHPositiveRead h (tc h)) Gin Gout raw (pH h) ω0)
local notation "Vh" h=>actualOldOccupiedSignedRootCoarseField432 C.cutC (0:Paper.Lattice M) h V

variable (keep:∀h,Finset (ActualOrdinaryCompressionLogKey (B h)))
variable (keepRi:Finset (ActualFirstStationaryScalarRootKey m.incIn))
variable (keepJi:Finset (ActualFirstStationaryUnitRootKey N))
variable (keepRo:Finset (ActualFirstStationaryScalarRootKey m.incOut))
variable (keepJo:Finset (ActualFirstStationaryUnitRootKey M))
variable (meshes:ActualFlagshipBareRectangleMeshFamily432 C.gaugeStep)
variable (v:ActualPhysicalRowScalars)
variable (X3:ActualClassicalC3CoverKey432 M×ActualStationaryHChannel→Finset (Paper.Lattice M))
variable (X4:ActualClassicalC4CoverKey432 M×ActualStationaryHChannel→Finset (Paper.Lattice M))
variable (SclKeep:Finset (ActualOldOutputSclKey432 M))
variable (SclWeight:ActualOldOutputSclKey432 M→ℝ)(hw:∀k,0≤SclWeight k)
local notation "Scl" h=>actualOldOutputSclSelectedPath432 S meshes (Vh h) v X3 X4 SclKeep SclWeight hw
local notation "P" h=>actualOldCumulativeScalarSelectedBank432 (fun (_:Unit)=>B h)
  s C.cutF C.cutC C.gaugeHs m.gaugeOut m.σin m.σout m.incIn m.Rin m.incOut m.Rout C.a m.lo m.hi
  keepRi keepJi keepRo keepJo (fun _=>keep h) (fun _=>Scl h) ()
variable (Q:ActualOldOccupiedPostOrbitRegister432 N M Key)
variable (key:∀h i j,(P h).Path i j→Key)
variable (χout:ℝ→ℝ)(rout tIn:ℝ)(χhard:Link N.val→ℝ→ℝ)

/-- Each actual channel same older scalar measured history,
literal same original complete root/contour finite keep
(h channel before selected truncation). Same geometric
orbit register supplies common remote decision. -/
def actualOldOccupiedCompleteProtectedScalarChannel432
    (z:A.used→ℝ)(h:ActualStationaryHChannel)(ω:ℂ):PathMatrix (Slot M) (Slot M):=
  actualOldOccupiedPulledScalarProtectedBank432 A S V p readVs 0 h ω0 (keep h)
    keepRi keepJi keepRo keepJo meshes v X3 X4 SclKeep SclWeight hw
    (fun _=>rfl) (fun _=>rfl)
    (fun i j q=>actualOldOccupiedPostOrbitNumeric432 Q h (key h i j q))
    χout rout tIn
    (fun e r=>χhard (actualOldOccupiedSignedRootFineStored432 s C.cutF 0 h e) r) ω z

def actualOldOccupiedCompleteProtectedScalarAverage432
    (z:A.used→ℝ)(ω:ℂ):PathMatrix (Slot M) (Slot M):=
  actualOldOccupiedGlobalProtectedScalarAverage432
    (actualOldOccupiedCompleteProtectedScalarChannel432 A S V Vs Us d0 χ readVs ω0 keep
      keepRi keepJi keepRo keepJo meshes v X3 X4 SclKeep SclWeight hw
      Q key χout rout tIn χhard z) C.cutC ω

/-- True complete scalar shape from the same fixed channel
contour anchor keep, no original naked scalar path identity.
Numeric z only changes coefficients of those very paths. -/
def actualOldOccupiedCompleteProtectedScalarHeld432(ω:ℂ):
    ActualHeldPathFamily (A.used→ℝ) (Slot M) (Slot M) where
  shape:=actualOldOccupiedCompleteProtectedScalarAverage432 A S V Vs Us d0 χ readVs ω0 keep
    keepRi keepJi keepRo keepJo meshes v X3 X4 SclKeep SclWeight hw Q key χout rout tIn χhard 0 ω
  coeff z i j q:=(actualOldOccupiedCompleteProtectedScalarAverage432 A S V Vs Us d0 χ readVs ω0 keep
    keepRi keepJi keepRo keepJo meshes v X3 X4 SclKeep SclWeight hw Q key χout rout tIn χhard z ω).coef i j q

end
end Step17Source.Occupied.Marked
