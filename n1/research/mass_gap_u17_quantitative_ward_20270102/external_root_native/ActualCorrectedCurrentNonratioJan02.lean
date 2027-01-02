import ActualCorrectedCurrentDirectRowsJan02
import ActualCorrectedCurrentProfileReadsJan02
import ActualExplicitGaugeOwnerOptionalJan02

/-! Direct concrete nonratio current optional evaluators on the
actual corrected gauge chart. P is the original complete numeric
packet from the explicit six nested current dispatcher, excluding
extra structural guards. The genuine hard raw-test list is
registered separately. No numerical protector callbacks.
Source-only cross-branch candidate. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open Step17Source.Occupied.ExplicitGaugeOwnerOptionalJan02
open Step17Source.Occupied.Reindex
open XuGap XuGap.Sprint19 XuGap.ActualFiniteSU2OverlapU01
  XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualSelectedGramWindowBinding851
  XuGap.ActualGeneratedMandatorySplit851 XuGap.ActualSixPhysicalRows851
  XuGap.ActualOldReversePhysicalOwnerGeometryValues432
  XuGap.ActualPhysicalFlatSymbolEntry851
open scoped BigOperators Matrix

variable {N M : ℕ+} {Read J I Seed : Type}
  [Fintype I] [Nonempty I] [DecidableEq I]
  [Fintype J] [Nonempty J] [DecidableEq J] [Fintype Seed]
local instance : NeZero N.val := ⟨N.ne_zero⟩
local instance : NeZero M.val := ⟨M.ne_zero⟩
local instance : PseudoMetricSpace (NativeSite M.val) := nativeCoarseMetric M.val
variable (S : ActualExplicitClassicalGaugeCarrierJan02 N M Read J)
local notation "C" => S.template.common
local notation "Tree" => S.tree
variable (V : Config M.val)
variable (T : ActualOldOrdinarySharedReferenceTable432 (I:=I) C.gaugeStep C.hNM C.cutF V)
variable (v : ActualPhysicalRowScalars) (Qcopy : Config M.val)
variable (cut : ℕ) (sites : Seed → Finset (NativeSite M.val)) (r : ℝ)
local notation "Act" => ActualOldOrdinaryActiveCol432 N M C.gaugeStep.L sites r Tree
local notation "RR" => ActualOldAllChannelInputRow432 N M
variable (A : ActualOrdinaryHeldPhysicalCoordinates N Act RR)
local notation "Used" => A.used
local notation "H" => ActualFirstSignedChannel432
local notation "F" => RegisteredFace N.val
local notation "B" => RegisteredBond M.val
local notation "Cc" => RegisteredFace M.val
local notation "K" => RegisteredComplement M.val
local notation "Pr" => ActualOldOwnerProfileKey432 F B N.val
local notation "Packet" => ActualOldCurrentReadPacket432 N.val M.val Act
local notation "active" => actualActiveLink sites C.gaugeStep.L r Tree
variable (anchorsTag : ActualOldReverseLikelihoodKey432 M.val → Finset (NativeSite M.val))
variable (covered : Site N.val → Bool)
local notation "OG" => explicitOwnerGeometry S V T v Qcopy cut sites r anchorsTag covered

variable (OV : ActualOwnerValues (Z:=Used→ℝ)(F:=F)(B:=B)(C:=Cc)(K:=K)
  (A:=InputRow F B)(H:=H)(De:=Link N.val)(Tag:=ActualOldReverseLikelihoodKey432 M.val)(Pr:=Pr))
-- In the physical direct compiler OV is literally explicitOwnerValues
-- on this S,V,T,Qcopy,A and the actual same moving tag tuple.

variable (χ : ℝ → ℝ) (cchart : ℝ) (β : ℂ)

/-- Default from exact actual owner value: same original profile p−1,
and concrete hard raw input list. Broad default uses no extra hard.
The caller registers rawHard from the original physical hard-test
packet before graph and passes actual OV, not another numeric law. -/
def actualCorrectedCurrentDefaultMayerJan02
    (rawHard : Pr → Finset (Link N.val))
    (q : actualOldOptionalDefaultRoster432 OG) (z : Used → ℝ) : ℂ :=
  actualOldOptionalDefaultValue432 OG OV
    (fun p z => actualCorrectedHardReadProfileJan02 A χ cchart v.t active (rawHard p) z)
    q z

/-- Genuine local-pair and Haar physical anchor, an element of
the original two projected endpoint anchors. -/
def actualCorrectedCurrentLinkRootJan02 (e : Link N.val) : Site M.val :=
  fromNativeSite (nativeCenteredParent (m:=M.val) C.gaugeStep.L e.1)

variable (Aflat : Matrix (Link N.val × Fin 3) (Link N.val × Fin 3) ℝ)
-- Aflat is the original same-table flat Gram (explicitFlatGram),
-- not an independently chosen determinant normalization.
local notation "Gram" => fullSelectedGram A.w A.rows
local notation "Win" => actualOldReversePhysicalAllWindows432 (N:=N) C.gaugeStep.L r

/-- Local determinant's numeric packet has no actual active raw/z
on its genuine no-frozen short source, hence b-only profile.
Original long determinant labels retain their exact exponents. -/
def actualCorrectedCurrentDetMayerJan02
    (P : Packet) (width : ℝ)
    (q : {p : ExplicitDetLabel N // explicitDetEligible S sites r p})
    (z : Used → ℝ) : ℂ :=
  match q.val with
  | .localPair e =>
    let root := actualCorrectedCurrentLinkRootJan02 S e
    let Cargs := (actualCorrectedProfileCoarseArgsJan02 C.gaugeStep P).toList
    let profile := actualCorrectedShortProfileJan02 A V
      (actualCorrectedProfileAxialFrameJan02 V root) χ width active Cargs [] z
    if profile=0 then 0 else
      Complex.exp (-(profile:ℂ)*
        (actualFirstPhysicalDeterminantNegativeLog432 Gram Aflat Win Win q.val:ℂ))-1
  | _ => Complex.exp (-(actualFirstPhysicalDeterminantNegativeLog432
      Gram Aflat Win Win q.val:ℂ))-1

local notation "Dcopy" => fun h => (explicitCopiedInput S V v Qcopy cut h).eval

/-- The original physical Haar is a single active three-color
radius. On the smooth short fixed-z source evaluate radius and
profile with the identical f_an local mean; no beta or rho.
A chosen Haar key retains its original outside-global-H304. -/
def actualCorrectedCurrentHaarMayerJan02
    (P : Packet) (width : ℝ)
    (q : actualOldOptionalHaarRoster432 (N:=N) (M:=M) C.gaugeStep.L sites r Tree)
    (z : Used → ℝ) : ℂ :=
  let e := q.val
  let locRows := actualCorrectedShortLocalAffineRowsJan02 T cut sites r Tree A.w ∅ {e}
  let root := actualCorrectedCurrentLinkRootJan02 S e
  let Cargs := (actualCorrectedProfileCoarseArgsJan02 C.gaugeStep P).toList
  let profile := actualCorrectedShortAffineProfileJan02 A Dcopy OG.selected locRows
    V (actualCorrectedProfileAxialFrameJan02 V root) χ width active Cargs [e] z
  if profile=0 then 0 else
    Complex.exp ((profile:ℂ)*
      (Real.log (actualOldOwnerHaarSincRatio432
        (actualCorrectedShortAffineRadiusJan02 A Dcopy OG.selected locRows z e)):ℂ))-1

local notation "Hs" => actualOldDiagonalHistory432 C.gaugeHs
local notation "Ff" => restrictActualRealMomentum
  (actualEllSymbol Hs C.row.σfine C.row.cdfine C.row.fineRoot)
local notation "Fc" => restrictActualRealMomentum
  (actualEllSymbol (actualOrdinaryPoleStep Hs C.gaugeStep)
    C.row.σout C.row.cdout C.row.outRoot)
local notation "QF" => {q:ActualOldNativeEllColumn432×ActualOldNativeEllColumn432//
  actualOldNativeEllTail432 cut q.1 q.2}
local notation "QC" => {q:ActualOldNativeEllColumn432×ActualOldNativeEllColumn432//
  actualOldNativeEllTail432 (cut/C.gaugeStep.L) q.1 q.2}

/-- True long fine current source retains physical raw U, signed
channel and complete registered hard read list, one original Mayer. -/
def actualCorrectedCurrentFineTailMayerJan02
    (rawHard : Finset (Link N.val)) (q : H×F×QF)
    (z : Used → ℝ) : ℂ :=
  let profile := actualCorrectedHardReadProfileJan02 A χ cchart v.t active rawHard z
  if profile=0 then 0 else
    Complex.exp (-β*(1/384:ℂ)*(profile:ℂ)*
      (actualOldNativeEllPair432 Ff
        (actualOldOrdinarySignedNativeField432 N C.cutF (A.rawNative z) q.1)
        v.t v.rsel q.2.1 q.2.2.val.1 q.2.2.val.2:ℂ))-1

/-- True long coarse current source retains raw V and opposite
sign, no hard regular fine argument. -/
def actualCorrectedCurrentCoarseTailMayerJan02 (q : H×Cc×QC) : ℂ :=
  Complex.exp (β*(1/384:ℂ)*
    (actualOldNativeEllPair432 Fc
      (actualOldOrdinarySignedNativeField432 M C.cutC V q.1)
      v.tc v.rsel q.2.1 q.2.2.val.1 q.2.2.val.2:ℂ))-1

end Step17Source.Occupied.Marked
