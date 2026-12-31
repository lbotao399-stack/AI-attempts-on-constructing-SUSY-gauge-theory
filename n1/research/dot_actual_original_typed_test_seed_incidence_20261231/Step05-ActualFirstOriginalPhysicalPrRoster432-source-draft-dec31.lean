import Step05ActualOriginalPrOptionalScalarReentry432
import Step05ActualOriginalQOptionalScalarReentry432
import Step05ActualHeldBroadChartOptionalScalarReentry432
import Step05ActualHeldRegularHaarOptionalScalarReentry432
import ActualFirstHardTwoOwnerInput432
import Mathlib.Tactic

/-! Concrete original first physical remaining Pr roster: fine/noise
partition, every actual fine q-test (including suppressed), broad
chart and Haar ratio on actual selected regular stored links.
These are the five literal original §11.1 kinds, not extra copies
of the raw/default/Pr optional callbacks. All selected regular
links come from the same actual held coordinate law. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Reindex
open XuGap.Sprint19 XuGap.NativeSchwartz XuGap.ActualFiniteSU2OverlapU01
  XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualReplicaPlaquette851
  XuGap.ActualPhysicalRowPriceBinding851
variable (N M:ℕ+)(L:ℕ)
local instance : NeZero (N*2).val:=⟨(N*2).ne_zero⟩
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩

abbrev ActualFirstOriginalRegularLink432 (regular:Finset (Link (N*2).val)):=
  {e//e∈regular}

abbrev ActualFirstOriginalPhysicalPr432 (F B:Type*)
    (regular:Finset (Link (N*2).val)):=
  F⊕(B⊕(NativeSite (N*2).val⊕
    (ActualFirstOriginalRegularLink432 N regular⊕
      ActualFirstOriginalRegularLink432 N regular)))

def actualFirstOriginalPrKind432 {F B:Type*}(regular:Finset (Link (N*2).val)):
    ActualFirstOriginalPhysicalPr432 N F B regular→OriginalShortMandatoryKind851
  | .inl _=>.finePlaquettePartition
  | .inr (.inl _)=>.coarseNoisePartition
  | .inr (.inr (.inl _))=>.coverageTest
  | .inr (.inr (.inr (.inl _)))=>.broadChart
  | .inr (.inr (.inr (.inr _)))=>.regularHaarRatio

variable {F B C K:Type*}[Fintype F][Fintype B][Fintype C][Fintype K]
  [DecidableEq F][DecidableEq B][DecidableEq C]
variable (X:Input (n:=(N*2).val)(m:=M.val)(F:=F)(B:=B)(C:=C)(K:=K))
variable (cutFine:Paper.Lattice (N*2))(cutMid:Paper.Lattice N)

def actualFirstPhysicalFineSiteParent432 (x:Site (N*2).val):NativeSite M.val:=
  compoundNativeParent N M L cutMid (siteEquiv (N*2) cutFine x)

/-- Exact physical anchor endpoints; all fine sites project by the
true hard2 parent then odd ordinary parent, not floor by 2L. -/
def actualFirstPhysicalPrRegularAnchors432 (e:Link (N*2).val):
    Finset (NativeSite M.val):=
  {actualFirstPhysicalFineSiteParent432 N M L cutFine cutMid e.1,
   actualFirstPhysicalFineSiteParent432 N M L cutFine cutMid (advance e.1 e.2)}

def actualFirstOriginalPrAnchors432 (regular:Finset (Link (N*2).val)):
    ActualFirstOriginalPhysicalPr432 N F B regular→Finset (NativeSite M.val)
  | .inl p=>firstFineIncident N M L cutMid
      (siteEquiv (N*2) cutFine (X.fx p),X.fμ p,X.fν p)
  | .inr (.inl b)=>physicalNoiseIncident X b
  | .inr (.inr (.inl x))=>
      {actualFirstPhysicalFineSiteParent432 N M L cutFine cutMid (fromNativeSite x)}
  | .inr (.inr (.inr (.inl e)))=>
      actualFirstPhysicalPrRegularAnchors432 N M L cutFine cutMid e.1
  | .inr (.inr (.inr (.inr e)))=>
      actualFirstPhysicalPrRegularAnchors432 N M L cutFine cutMid e.1

/-- The same five original profile value subbanks. Fine/noise
nondefault status is the fixed actual Sf/Sn choice; q-suppression
value one does not remove its physical query label. The regular
Haar value is its original globally bounded chart extension, not
unprotected logarithm. -/
def actualFirstOriginalPrValue432 (regular:Finset (Link (N*2).val))
    (Sf:Finset F)(Sn:Finset B)(fineDefault:F→ℝ)(noiseDefault:B→ℝ)
    (qEligible:NativeSite (N*2).val→Bool)
    (qValue:NativeSite (N*2).val→ℂ)
    (chart haar:ActualFirstOriginalRegularLink432 N regular→ℝ):
    ActualFirstOriginalPhysicalPr432 N F B regular→ℂ
  | .inl p=>if p∈Sf then (1-fineDefault p:ℝ) else (fineDefault p:ℝ)
  | .inr (.inl b)=>if b∈Sn then (1-noiseDefault b:ℝ) else (noiseDefault b:ℝ)
  | .inr (.inr (.inl x))=>if qEligible x then qValue x else 1
  | .inr (.inr (.inr (.inl e)))=>(chart e:ℂ)
  | .inr (.inr (.inr (.inr e)))=>(haar e:ℂ)

/-- Nondefault and ineligible q never become selected optional
default factors. Mandatory H300/H304 ownership is handled by SAME
actual kind/anchors, not a second optional role for Q/chart/Haar. -/
def actualFirstOriginalPrOptionalEligible432 (regular:Finset (Link (N*2).val))
    (Sf:Finset F)(Sn:Finset B)(qEligible:NativeSite (N*2).val→Bool):
    ActualFirstOriginalPhysicalPr432 N F B regular→Prop
  | .inl p=>p∉Sf
  | .inr (.inl b)=>b∉Sn
  | .inr (.inr (.inl x))=>qEligible x=true
  | .inr (.inr (.inr (.inl _)))=>True
  | .inr (.inr (.inr (.inr _)))=>True

section Held
variable {I R KLabel:Type*}[Fintype I][DecidableEq I][Fintype R]
variable (w:Windows I (Link (N*2).val×Fin 3))
variable (A:Rows (Link (N*2).val×Fin 3) R)(g:ℝ)
variable (heldX:(I→ℝ)→Input (n:=(N*2).val)(m:=M.val)(F:=F)(B:=B)(C:=C)(K:=K))
variable (regular:Finset (Link (N*2).val))
variable (Sf:Finset F)(Sn:Finset B)
variable (selectedK:Finset KLabel)(originalSupport:KLabel→Finset (NativeSite (N*2).val))
variable (χ:ℝ→ℝ)(δ W:ℝ)
variable (chart haarExtension:Link (N*2).val→(Fin 3→ℝ)→ℝ)

/-- Concrete held numerical profile roster: exact physical fine/noise
default, exact original selected K coverage, and actual same affine
held coordinate. Original larger Haar profile has its own true
support and is one throughout broad chart support; this is one
accepted original smooth extension, not an independently changed
physical field. -/
def actualFirstOriginalHeldPrValue432 (z:I→ℝ):
    ActualFirstOriginalPhysicalPr432 N F B regular→ℂ:=by
  classical
  exact actualFirstOriginalPrValue432 N regular Sf Sn
    (fun p=>actualFirstRawDefaultValue432 (heldX z) χ δ W (.inl p))
    (fun b=>actualFirstRawDefaultValue432 (heldX z) χ δ W (.inr b))
    (fun x=>decide (actualOriginalQEligible432 selectedK originalSupport x))
    (actualOriginalQValue432 (heldX z))
    (fun e=>actualHeldBroadChartValue432 w A g chart z e.1)
    (fun e=>actualHeldBroadChartValue432 w A g haarExtension z e.1*
      actualHeldRegularHaarRatio432 w A g z e.1)

/-- Suppressed q remains one physical label and numerical value one;
its original incident test and selected K query remain in geometry. -/
theorem actualFirstOriginalHeldPrSuppressedQ432 (z:I→ℝ)
    (x:NativeSite (N*2).val)(hx:x∈selectedK.biUnion originalSupport):
    actualFirstOriginalHeldPrValue432 N M w A g heldX regular Sf Sn
      selectedK originalSupport χ δ W chart haarExtension z (.inr (.inr (.inl x)))=1:=by
  classical
  simp [actualFirstOriginalHeldPrValue432,actualFirstOriginalPrValue432,
    actualOriginalQEligible432,hx]

end Held

end Step17Source.Occupied.Marked
