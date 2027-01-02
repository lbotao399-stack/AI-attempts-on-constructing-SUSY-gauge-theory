import ActualOldSameBorelWeakLogCapRebound432
import ActualOldPhysicalBasedChordBound432
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualFrameCompletedProjector851
  XuGap.ActualNativeCurvatureChord851 XuGap.ActualRepairCompactAngle851
  XuGap.ActualFrameRowMinimizer851 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualOldReverseRawTaggedPredictor432
  XuGap.ActualNativeSignedPathStokes948 XuGap.ActualNativePathEdit948 XuGap.ActualPhysicalFlatSymbolEntry851
  XuGap.ActualU1AdjointAlgebraU01 XuGap.ActualRepairCompatiblePair851 XuGap.ActualRepairPathCompatibility851
open XuGap.ActualNativeGroupedPathPrice851 XuGap.ActualNativeQuaternionChord851
open scoped Matrix BigOperators Matrix.Norms.Operator
noncomputable section
set_option synthInstance.maxSize 4000
set_option maxHeartbeats 1500000
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}
variable (T:ActualFirstSharedProtectedSiteTable432 N M step.L step.J (I:=I))
variable {TagA TagB:Type}[Fintype TagA][Nonempty TagA][Fintype TagB][Nonempty TagB]
local instance : Nonempty (Fin 4→Fin step.L):=⟨fun _=>⟨0,step.hL⟩⟩
variable (axialDecode:Site M.val→TagA→I×FrameOrder)
variable (member:Link M.val→TagB→I)(decode:Link M.val→(Fin step.J→Fin 4→Fin step.L)→TagB)
variable (δF δQ Cn:ℝ)
local notation "G" => actualOldNativeRawSharedSiteGeometry432 (hNM:=hNM) T axialDecode member decode δF δQ Cn


include axialDecode member decode δF δQ Cn in
/-- All actual based orders (not just chosen order) in one physical
local gauge. Root conjugation changes no compact chord. Fixed pair
and root path read bounds yield a true base bank bound. -/
theorem actualOldNativeAllOrdersBasedChordFromLocalGauge432
    (g:Site N.val→SU2)(U:Config N.val)(y:Site M.val)(K:ℕ)(α:ℝ)(hα:0≤α)
    (hPair:∀i j o,(actualOrderedLiftRoute o (T.lift j-T.lift i)).length≤K)
    (hRoot:∀i o,(actualOrderedLiftRoute o (T.lift i)).length≤K)
    (hP:∀i j o,∀f∈actualRouteReads
      (endSigned (fineCenter step.L step.hL hNM y) (canonicalRoute (T.lift i)))
      (actualOrderedLiftRoute o (T.lift j-T.lift i)),chord (actualOldLocalGaugeField432 g U f)≤α)
    (hR:∀i o,∀f∈actualRouteReads (fineCenter step.L step.hL hNM y) (actualOrderedLiftRoute o (T.lift i)),
      chord (actualOldLocalGaugeField432 g U f)≤α)
    (σ:FrameOrder)(i j:I)(o:FrameOrder):
    chord (actualOldOrderedCompactBasedPair432 U
      (actualOrderedFrameTable (fineCenter step.L step.hL hNM y) T.lift σ) i j o)≤3*(K:ℝ)*α:=by
  let Tσ:ActualFirstSharedProtectedSiteTable432 N M step.L step.J (I:=I):={T with order:=fun _=>σ}
  have hg:=actualOldSameBorelWeakBasedChordGauge432 (hNM:=hNM) Tσ axialDecode member decode δF δQ Cn g U y i j o
  change chord (actualOldOrderedCompactBasedPair432 (actualOldLocalGaugeField432 g U)
      (actualOrderedFrameTable (fineCenter step.L step.hL hNM y) T.lift σ) i j o)=_ at hg
  rw [←hg]
  exact actualOldPhysicalBasedChordBound432 (actualOldLocalGaugeField432 g U)
    (fineCenter step.L step.hL hNM y) T.lift σ K α hα hPair hRoot hP hR i j o

/-- Actual before-L route price variant: pair and preliminary path
chord caps may come from the exact copied crossing count, not fine
length times individual link bound. -/
theorem actualOldNativeAllOrdersBasedChordFromPathChords432
    (g:Site N.val→SU2)(U:Config N.val)(y:Site M.val)(ε:ℝ)
    (hP:∀i j o,chord (rawPair432 G (actualOldLocalGaugeField432 g U) y i j o)≤ε)
    (hR:∀i o,chord (rawRoot432 G (actualOldLocalGaugeField432 g U) y i o)≤ε)
    (σ:FrameOrder)(i j:I)(o:FrameOrder):
    chord (actualOldOrderedCompactBasedPair432 U
      (actualOrderedFrameTable (fineCenter step.L step.hL hNM y) T.lift σ) i j o)≤3*ε:=by
  let Tσ:ActualFirstSharedProtectedSiteTable432 N M step.L step.J (I:=I):={T with order:=fun _=>σ}
  have hg:=actualOldSameBorelWeakBasedChordGauge432 (hNM:=hNM) Tσ axialDecode member decode δF δQ Cn g U y i j o
  change chord (actualOldOrderedCompactBasedPair432 (actualOldLocalGaugeField432 g U)
      (actualOrderedFrameTable (fineCenter step.L step.hL hNM y) T.lift σ) i j o)=_ at hg
  rw [←hg]
  rw [actualOldNativeRawBasedPairRead432 (hNM:=hNM) Tσ axialDecode member decode δF δQ Cn]
  let p:=rawRoot432 G (actualOldLocalGaugeField432 g U) y i σ
  let q:=rawPair432 G (actualOldLocalGaugeField432 g U) y i j o
  let r:=rawRoot432 G (actualOldLocalGaugeField432 g U) y j σ
  change chord (p*q*r⁻¹)≤3*ε
  have h1:=nativeChordMul p q
  have h2:=nativeChordMul (p*q) r⁻¹
  rw [chordInv] at h2
  linarith [hP i j o,hR i σ,hR j σ]

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeAllOrdersBasedChordFromLocalGauge432
#print axioms Step17Source.Occupied.Marked.actualOldNativeAllOrdersBasedChordFromPathChords432
