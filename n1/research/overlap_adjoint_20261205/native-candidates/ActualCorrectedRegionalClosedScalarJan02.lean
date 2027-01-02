import ActualOriginalMaskFrozenScalarLedgerJan02
import ActualOldCumulativeHybridScalarDifference432

/-! Literal missing zero-letter comparison scalar source, represented
as a separate closed scalar bank BEFORE original component selection.
Every individual (region, prior physical root path) retains its own
label, actual same-label signed difference and both endpoint reads.
No second graph exponential or extra first-incidence factorial.
Native replay pending. -/
noncomputable section
namespace Step17Source.Occupied.OriginalCorrectedRegionalClosedScalarJan02
open Step17Source.Occupied.Marked Step17Source.Occupied.HardTwo
open Paper.ActualAuthorGeneratedExteriorRead432 OriginalActualCompletePathMatrix948
open XuGap.ActualFiniteSU2OverlapU01
open scoped BigOperators Matrix
variable {N M:ℕ+}{Read:Type}{q:ℕ}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local notation "FS" => Paper.ActualAuthorGeneratedExteriorRead432.Slot N
local notation "PS" => Paper.ActualAuthorGeneratedExteriorRead432.Slot M
variable (s:ActualSmoothOccupiedStep)(cutF:Paper.Lattice N)(cutC:Paper.Lattice M)
variable (Fσ Vstar:Paper.GaugeField N)
variable (regionOf:ActualMidStoredLink432 N→Option (Fin q))
variable (gaugeHs:List ActualOrdinaryHistoryStep)(σ:ℝ)
variable (inc:ActualStationaryAxisIncidence N)(Rin:ActualStationaryScalarTensor N)(a:ℝ)
variable (keepR:Finset (ActualFirstStationaryScalarRootKey inc))
variable (keepJ:Finset (ActualFirstStationaryUnitRootKey N))
local notation "I" stage=>actualOldCumulativeHybridScalar432 s cutF Fσ Vstar regionOf stage
  gaugeHs σ inc Rin a keepR keepJ
variable (rF rVs query:(Paper.Lattice N×Fin 4)→List Read)

/-- Same original prior R/J path label at consecutive hybrid values.
The native donor already shifts the current fine centered field
to its own earlier chart exactly once; Fsigma is the corrected
origin and no raw X is used. -/
def regionalFineDifference (j:Fin q):PathMatrix FS FS where
  Path x y:=(I (j.val+1)).Path x y
  finite x y:=(I (j.val+1)).finite x y
  coef x y p:=(I j.val).coef x y p-(I (j.val+1)).coef x y p
  weight x y p:=(I (j.val+1)).weight x y p
  weight_nonneg x y p:=(I (j.val+1)).weight_nonneg x y p

theorem regionalFineDifference_exact (j:Fin q)(i:FS)
    (p:(regionalFineDifference s cutF Fσ Vstar regionOf gaugeHs σ inc Rin a keepR keepJ j).Path i i):
    (regionalFineDifference s cutF Fσ Vstar regionOf gaugeHs σ inc Rin a keepR keepJ j).coef i i p=
      actualOldCumulativeHybridScalarDifference432 s cutF Fσ Vstar regionOf j
        gaugeHs σ inc Rin a keepR keepJ i p := rfl

def regionalFineDifferenceReads (j:Fin q)(x y:FS)
    (p:(regionalFineDifference s cutF Fσ Vstar regionOf gaugeHs σ inc Rin a keepR keepJ j).Path x y):
    List Read :=
  actualOldCumulativeHybridScalarReads432 s cutF Fσ Vstar regionOf j.val
    gaugeHs σ inc Rin a keepR keepJ rF rVs query x y p ++
  actualOldCumulativeHybridScalarReads432 s cutF Fσ Vstar regionOf (j.val+1)
    gaugeHs σ inc Rin a keepR keepJ rF rVs query x y p

/-- Existing exact one-site fine root-to-parent routing, not a new
coordinate shift or scalar volume normalization. -/
def regionalParentDifference (j:Fin q):PathMatrix PS PS :=
  actualOrdinaryScalarToParent
    (regionalFineDifference s cutF Fσ Vstar regionOf gaugeHs σ inc Rin a keepR keepJ j)
    s.L cutF cutC

local notation "RP" j=>regionalParentDifference s cutF cutC Fσ Vstar regionOf gaugeHs σ inc Rin a keepR keepJ j

def regionalParentDifferenceReads (j:Fin q)(x y:PS)(p:(RP j).Path x y):List Read :=
  regionalFineDifferenceReads s cutF Fσ Vstar regionOf gaugeHs σ inc Rin a keepR keepJ
    rF rVs query j p.val.1 p.val.1 p.val.2

/-- The actual zero-letter scalar generator: one distinct typed
region ordinal plus individual prior physical root (including all
H/translation/color and R/J labels). This is intentionally NOT the
summed telescoping difference as one global scalar occurrence. -/
def actualRegionalClosedScalarBank:PathMatrix PS PS where
  Path x y:=Σj:Fin q,(RP j).Path x y
  finite x y:=by
    letI:∀j:Fin q,Fintype ((RP j).Path x y):=fun j=>(RP j).finite x y
    infer_instance
  coef x y p:=(RP p.1).coef x y p.2
  weight x y p:=(RP p.1).weight x y p.2
  weight_nonneg x y p:=(RP p.1).weight_nonneg x y p.2

def actualRegionalClosedScalarReads (x y:PS)
    (p:(actualRegionalClosedScalarBank s cutF cutC Fσ Vstar regionOf
      gaugeHs σ inc Rin a keepR keepJ).Path x y):List Read :=
  regionalParentDifferenceReads s cutF cutC Fσ Vstar regionOf gaugeHs σ inc Rin a keepR keepJ
    rF rVs query p.1 x y p.2

theorem regionalParentTrace (j:Fin q):
    Matrix.trace (signed (RP j))=
      Matrix.trace (signed (regionalFineDifference s cutF Fσ Vstar regionOf
        gaugeHs σ inc Rin a keepR keepJ j)) :=
  actualOrdinaryScalarParentTrace _ _ _ _

theorem regionalFineDifference_signed (j:Fin q):
    signed (regionalFineDifference s cutF Fσ Vstar regionOf gaugeHs σ inc Rin a keepR keepJ j)=
      signed (I j.val)-signed (I (j.val+1)) := by
  classical
  ext x y
  simp [signed,regionalFineDifference,Finset.sum_sub_distrib]

theorem regionalClosedScalar_signed:
    signed (actualRegionalClosedScalarBank s cutF cutC Fσ Vstar regionOf
      gaugeHs σ inc Rin a keepR keepJ)=∑j:Fin q,signed (RP j) := by
  classical
  ext x y
  simp [signed,actualRegionalClosedScalarBank,Fintype.sum_sigma]

theorem finiteRegionTraceTelescope (t:ℕ→ℂ):
    (∑j:Fin q,t j.val-t (j.val+1))=t 0-t q := by
  rw [Fin.sum_univ_eq_sum_range]
  exact Step17Source.Occupied.OriginalMaskFrozenScalarLedgerJan02.regional_scalar_telescope t q

/-- Algebraic complete finite root sums telescope after exact
parent routing. Pricing retains each constituent regional
label before taking absolute values. -/
theorem regionalClosedScalarTraceTelescope:
    Matrix.trace (signed (actualRegionalClosedScalarBank s cutF cutC Fσ Vstar regionOf
      gaugeHs σ inc Rin a keepR keepJ))=
      Matrix.trace (signed (I 0))-Matrix.trace (signed (I q)) := by
  classical
  rw [regionalClosedScalar_signed,Matrix.trace_sum]
  simp_rw [regionalParentTrace,regionalFineDifference_signed,Matrix.trace_sub]
  exact finiteRegionTraceTelescope (q:=q) (fun j=>Matrix.trace (signed (I j)))

theorem regionalHybridBegin : actualHybridMidField432 Fσ Vstar regionOf 0=Fσ := by
  funext e
  unfold actualHybridMidField432
  cases h:regionOf e <;> simp [h]

theorem regionalHybridEnd
    (hComplete:∀e,regionOf e=none→Fσ e=Vstar e):
    actualHybridMidField432 Fσ Vstar regionOf q=Vstar := by
  funext e
  unfold actualHybridMidField432
  cases h:regionOf e with
  | none=>simp [h,hComplete e h]
  | some j=>simp [h,j.isLt]

/-- Current fine Fsigma old-own shift is literally the incoming
base scalar's field and same region root register. -/
theorem regionalBeginOwnField
    (U:Config N.val)(hF:Fσ=Step17Source.Occupied.OriginalOneSiteGeneratedBanksJan02.centeredFineOfOriginal
      N s.L cutF U)(e:Paper.Lattice N×Fin 4):
    actualHybridMidField432 Fσ Vstar regionOf 0
        (e.1+(fun _=>(((s.L-1)/2:ℕ):ZMod N.val)),e.2)=
      Step17Source.Occupied.OriginalOneSiteGeneratedBanksJan02.centeredCoarseOfOriginal N cutF U e := by
  rw [regionalHybridBegin,hF]
  exact (Step17Source.Occupied.OriginalMaskFrozenScalarLedgerJan02.correctedOldOwnScalarFieldEq
    s.L cutF U e).symm

/-- A scalar difference is zero if its two actual paired values coincide.
One must match labels before absolute values, not price two global sums. -/
theorem regionalFineDifference_zero (j:Fin q)(x y:FS)
    (p:(regionalFineDifference s cutF Fσ Vstar regionOf gaugeHs σ inc Rin a keepR keepJ j).Path x y)
    (h:(I j.val).coef x y p=(I (j.val+1)).coef x y p):
    (regionalFineDifference s cutF Fσ Vstar regionOf gaugeHs σ inc Rin a keepR keepJ j).coef x y p=0 :=
  sub_eq_zero.mpr h

end Step17Source.Occupied.OriginalCorrectedRegionalClosedScalarJan02
end
