import ActualFirstSelectedMeasuredChartFromRaw432
import ActualFirstFrozenPhysicalVector432
import Step05ActualFirstMixedHeldKernelScore432

/-! Same actual selected first chart under physical output variation.
The original sites/active/Used/loc/windows/frozen UF are fixed before
forming the curve. The raw tagged bank is evaluated at the actual
moving copy, while strict local measured table only feeds selected
dQ. No global hUnit. Source candidate pending original import
closure, not an elaboration receipt. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open Step17Source.Occupied.Marked Step17Source.Occupied.Reindex
open XuGap.Sprint19 XuGap.ActualFiniteSU2OverlapU01
  XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualPhysicalRowPriceBinding851
  XuGap.ActualOldReverseRawTaggedPredictor432 XuGap.ActualNativeCurvatureChord851
  XuGap.ActualFrameCompletedProjector851 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualGeneratedAffineMask851
open scoped BigOperators Matrix
open Matrix XuGap.ActualSixPhysicalRows851
variable {N M:ℕ+}{P X Seed:Type}[Fintype P][Nonempty P][DecidableEq P][Fintype Seed]
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : NeZero (N*2).val:=⟨(N*2).ne_zero⟩
local instance : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
local notation "H" => ActualFirstSignedChannel432
local notation "F" => RegisteredFace (N*2).val
local notation "B" => RegisteredBond M.val
local notation "C" => RegisteredFace M.val
local notation "K" => RegisteredFirstComplement N M
local notation "InputP" => Input (n:=(N*2).val)(m:=M.val)(F:=F)(B:=B)(C:=C)(K:=K)
variable (step:ActualOrdinaryHistoryStep)(hNM:N.val=step.L*M.val)
variable (cutF:Paper.Lattice(N*2))(cutN:Paper.Lattice N)(cutOut:Paper.Lattice M)
variable (W:X→Config M.val)
variable (T:ActualFirstSharedProtectedSiteTable432 N M step.L step.J (I:=P))
local notation "Box" => Fin 4→Fin step.L
local instance : Nonempty Box:=⟨fun _=>⟨0,step.hL⟩⟩
variable {TagA TagB:Type*}[Fintype TagA][Nonempty TagA][Fintype TagB][Nonempty TagB]
variable (axialDecode:Site M.val→TagA→P×FrameOrder)
variable (member:Link M.val→TagB→P)(decode:Link M.val→(Fin step.J→Box)→TagB)
variable (δF δQ Cn:ℝ)
variable (hard:ActualHardRowConstants)(soft:ActualFirstSoftConstants)
variable (v:ActualPhysicalRowScalars)(a:Site M.val→TagA)(b:Link M.val→TagB)(hδ:δQ≤1)(rad:ℕ)
variable (sites:Seed→Finset(NativeSite M.val))(r:ℝ)(tree:FineLink N→Bool)

local notation "I" => ActiveCol N M step.L sites cutN r tree
local notation "R" => AffineSlot F B H
local notation "Copy" x => actualFirstCompoundNativeCopy432 step.L cutF cutN (W x)
local notation "UC" x => actualNativeFieldToPaper (N*2) cutF (Copy x)
local notation "PB" => actualFirstTrueRawNoisePotential432 step hNM cutN T

/-- The actual original selected endpoint set is computed once
from the fixed physical seed and active sets of the source record.
It is not a numerical nonzero detector at x. -/
def actualFirstFixedCurveEndpoints432 (h:H):Finset(Site M.val):=by
  classical
  exact Finset.univ.filter fun y=>∃b:B,
    actualCompoundSelectedRow N M step.L sites cutN r tree (PB h) b=true ∧
      (y=b.1∨y=advance b.1 b.2)

local notation "Sel" => actualFirstFixedCurveEndpoints432 step hNM cutN T sites r tree
local notation "V" x h => sourceConfig N cutN
  (Paper.fermionLinks (actualFirstReferenceUcopy432 N (cutN+1) (UC x) h))
local notation "root" y=>fineCenter step.L step.hL hNM y
variable (eps:ℝ)(heps:0≤eps)(hsmall:actualOldCompactWeakLogBound432 P eps<Real.pi)
variable (hWeak:∀x h y,y∈Sel h→∀i j o,
  chord (actualOldOrderedCompactBasedPair432 (V x h)
    (actualOrderedFrameTable (root y) T.lift (T.order y)) i j o)≤eps)

/-- Actual copied raw tagged input (including fallback on unselected
bonds). Same W and same copied physical field in both fine slots. -/
def actualFirstFixedCurveCopiedInput432 (x:X):H→InputP:=
  actualFirstRawTaggedAllChannelInput432 N M step.L step.J cutN cutF cutOut
    T step.hL hNM axialDecode member decode δF δQ Cn hard soft step v
    (UC x) (UC x) (actualNativeFieldToPaper M cutOut (W x)) a b hδ rad

local notation "XC" x => actualFirstFixedCurveCopiedInput432 step hNM cutF cutN cutOut W T
  axialDecode member decode δF δQ Cn hard soft v a b hδ rad x

def actualFirstFixedCurveMeasuredTable432 (x:X):
    ActualFirstProtectedReferenceTable432 N M (I:=P) step hNM cutN (cutN+1) (UC x):=
  actualFirstSamePatchStrictMeasuredReference432 step hNM cutN (cutN+1) (UC x)
    T Sel eps heps hsmall (hWeak x)

local notation "MT" x=>actualFirstFixedCurveMeasuredTable432 step hNM cutF cutN W T
  sites r tree eps heps hsmall hWeak x

variable (UF:Config (N*2).val)(aCap:ℝ)(χ:ℝ→ℝ)
local notation "frozenVec" x=>actualFirstFrozenPhysicalVector432 N cutF UF (Copy x) aCap χ
local notation "radius"=>Nat.floor ((step.L:ℝ)*r/5)
local notation "windows"=>compoundWindows N M step.L sites cutN r tree radius
local notation "frozenMask"=>fun e:Link (N*2).val=>
  actualCompoundFrozenLink N M step.L sites cutN r tree (siteEquiv (N*2) cutF e.1,e.2)

/-- The exact original selected physical row curve has fixed row
carrier and actual geometry. The complete measured potential is
the same original raw PB by the unchanged-geometry reentry. -/
def actualFirstFixedCurveRows432 (x:X):Rows (FineCol N) R:=
  actualFirstSelectedBranchRows432 N M (MT x) cutF rad sites r tree (frozenVec x) (XC x)

local notation "rows" x=>actualFirstFixedCurveRows432 step hNM cutF cutN cutOut W T
  axialDecode member decode δF δQ Cn hard soft v a b hδ rad sites r tree
  eps heps hsmall hWeak UF aCap χ x

variable (used:Finset I)(unused:I→ℝ)(y:ℝ)(hy:0<y)

def actualFirstFixedSelectedHeldCurve432(x:X):ActualFirstHeldPhysicalCoordinates N I R:=
  actualFirstNativeHeldFromRegistered432 step.L cutF cutN (W x) windows (rows x)
    used UF frozenMask unused y hy

local notation "A" x=>actualFirstFixedSelectedHeldCurve432 step hNM cutF cutN cutOut W T
  axialDecode member decode δF δQ Cn hard soft v a b hδ rad sites r tree
  eps heps hsmall hWeak UF aCap χ used unused y hy x

/-- Exact fixed-chart fields, independent of the physical output
direction. The covariance and actual mean are deliberately absent
from this equality: they vary through the same rows x. -/
theorem actualFirstFixedSelectedHeldCurveGrid432 (x x0:X):
    (A x).used=(A x0).used ∧
    (A x).w.loc=(A x0).w.loc ∧
    (A x).w.patch=(A x0).w.patch ∧
    (A x).w.active=(A x0).w.active ∧
    (A x).frozen=(A x0).frozen ∧
    (A x).UF=(A x0).UF ∧
    (A x).unused=(A x0).unused ∧
    (A x).cut=(A x0).cut ∧
    (A x).y=(A x0).y:=by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

/-- The actual determinant's same selected Gram throughout this
fixed physical curve. The original denominator is the literal
flat same-tag/tree bank, not a parameter-dependent independent fit. -/
def actualFirstFixedCurveDeterminant432 {Z:Type}(x:X):
    ActualFirstHeldDeterminantInputs432 N M (Seed:=Seed)(H:=H)(Z:=Z):=
  actualFirstSelectedBranchDeterminant432 N M (MT x) hard soft v cutF cutOut (cutOut+1) rad
    sites r radius tree (frozenVec x) (XC x)

theorem actualFirstFixedCurveDetGram432 {Z:Type}(x:X)(z:Z):
    actualFirstHeldSelectedDetGram432 N M step.L
      (actualFirstFixedCurveDeterminant432 step hNM cutF cutN cutOut W T
        axialDecode member decode δF δQ Cn hard soft v a b hδ rad sites r tree
        eps heps hsmall hWeak UF aCap χ (Z:=Z) x) z=
    XuGap.ActualSelectedGramWindowBinding851.fullSelectedGram windows (rows x):=rfl

/-- Direct same-curve receipt for the original held density score.
The held physical roster is the actual complete hard-role union;
the two membership fields are supplied by the existing physical
ActiveCol/Used embedding, not a globally chosen representative. -/
def actualFirstFixedSelectedHeldCurveReceipt432 (x0:X)
    (held:Finset (Link (N*2).val))
    (active:∀e∈held,∀c:Fin 3,∃i:I,(A x0).w.loc i=(e,c)∧i∈(A x0).used)
    (notFrozen:∀e∈held,(A x0).frozen e=false):
    ActualFirstMixedHeldLinkReceipt432 (A x0) (fun x=>A x) where
  held:=held
  active:=active
  notFrozen:=notFrozen
  usedEq _:=rfl
  locEq _:=rfl
  patchEq _:=rfl
  activeEq _:=rfl
  frozenEq _:=rfl
  UFEq _:=rfl
  unusedEq _:=rfl
  cutEq _:=rfl
  yEq _:=rfl

/-! The literal physical row evaluator computes the hard carry
clamp and m0 mask. At a regular component threshold equality the
original proof differentiates the GOOD extension instead. Change
only the offset rows actually read by this component's complete
windows/explicit mean packets, retaining the same linear rows and
frozen term. -/
variable (relevant:Finset R)
local notation "PF" => actualFirstSignedFineParentPotential432 N cutF (cutN+1) rad
local notation "sf" => fun h=>actualCompoundSelectedRow N M step.L sites cutN r tree (PF h)
local notation "sb" => fun h=>actualCompoundSelectedRow N M step.L sites cutN r tree (PB h)

/-- Exact correction from raw selected D.pull to the same D.M
times the unmasked good output vector. The actual original selected
row sign is e-pull, hence the correction is +pull-M*coarse. -/
def actualFirstFixedCurveGoodOffsetCorrection432(x:X)(ar:R):ℝ:=
  if ar∈relevant ∧ actualAffineRowSelected sf sb ar=true then
    let D:=(XC x ar.1).eval
    Real.sqrt (1/384:ℝ)*(pull D ar.2-(D.M*ᵥ D.coarse) ar.2)
  else 0

local notation "correction" x ar=>actualFirstFixedCurveGoodOffsetCorrection432
  step hNM cutF cutN cutOut W T axialDecode member decode δF δQ Cn hard soft v a b hδ
  rad sites r tree relevant x ar

def actualFirstFixedCurveGoodRows432(x:X):Rows (FineCol N) R where
  L:=(rows x).L
  f:=fun ar=>(rows x).f ar+correction x ar

local notation "goodRows" x=>actualFirstFixedCurveGoodRows432 step hNM cutF cutN cutOut W T
  axialDecode member decode δF δQ Cn hard soft v a b hδ rad sites r tree
  eps heps hsmall hWeak UF aCap χ relevant x

/-- Actual original full local good-output read condition, including
threshold equality, gives no offset change at the evaluation chart.
This is weaker and more precise than demanding every coarse row
globally good outside the actual component's complete queries. -/
theorem actualFirstFixedCurveGoodRows_eq432(x:X)
    (hgood:∀ar∈relevant,actualAffineRowSelected sf sb ar=true→
      let D:=(XC x ar.1).eval
      pull D ar.2=(D.M*ᵥ D.coarse) ar.2):
    goodRows x=rows x:=by
  apply Rows.ext
  · rfl
  · funext ar
    unfold actualFirstFixedCurveGoodRows432
    change (rows x).f ar+correction x ar=(rows x).f ar
    unfold actualFirstFixedCurveGoodOffsetCorrection432
    split_ifs with h
    · rw [hgood ar h.1 h.2,sub_self,mul_zero,add_zero]
    · exact add_zero _

/-- The actual mixed held score curve uses this local original
good extension, the same structural fixed masks and same complete
Used marginal, not an independent new mean or Gaussian. -/
def actualFirstFixedGoodSelectedHeldCurve432(x:X):ActualFirstHeldPhysicalCoordinates N I R:=
  actualFirstNativeHeldFromRegistered432 step.L cutF cutN (W x) windows (goodRows x)
    used UF frozenMask unused y hy

local notation "AG" x=>actualFirstFixedGoodSelectedHeldCurve432 step hNM cutF cutN cutOut W T
  axialDecode member decode δF δQ Cn hard soft v a b hδ rad sites r tree
  eps heps hsmall hWeak UF aCap χ used unused y hy relevant x

def actualFirstFixedGoodHeldCurveReceipt432(x0:X)(held:Finset (Link (N*2).val))
    (active:∀e∈held,∀c:Fin 3,∃i:I,(AG x0).w.loc i=(e,c)∧i∈(AG x0).used)
    (notFrozen:∀e∈held,(AG x0).frozen e=false):
    ActualFirstMixedHeldLinkReceipt432 (AG x0) (fun x=>AG x) where
  held:=held
  active:=active
  notFrozen:=notFrozen
  usedEq _:=rfl
  locEq _:=rfl
  patchEq _:=rfl
  activeEq _:=rfl
  frozenEq _:=rfl
  UFEq _:=rfl
  unusedEq _:=rfl
  cutEq _:=rfl
  yEq _:=rfl

end Step17Source.Occupied.HardTwo
