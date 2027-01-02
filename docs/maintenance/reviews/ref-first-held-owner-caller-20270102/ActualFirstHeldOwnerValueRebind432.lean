import Step05ActualFirstHeldMandatoryPhysicalPrValues432
import Step05ActualFirstHeldMandatoryPhysicalGeometry432
import ActualFirstHeldAffineUnweighted432
import ActualFirstSeedSitesShapeAgreement432
import ActualFirstGeneratedOwnerPrimitiveNumerics432
import ActualFirstHeldFromPhysicalSelectedRows432

/-! Source candidate actual fixed/moving inputs and exact mandatory
values, derived from one held chart. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Reindex
open XuGap.Sprint19 XuGap.ActualFiniteSU2OverlapU01
  XuGap.ActualGeneratedComponentIntegrated851 XuGap.ActualSixPhysicalRows851
  XuGap.ActualPhysicalRowPriceBinding851 XuGap.ActualOldReverseRawTaggedPredictor432
variable {N M:ℕ+}{I P KL Seed:Type}[Fintype I][DecidableEq I][Fintype Seed]
  [Fintype P][Nonempty P][DecidableEq P]
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : NeZero (N*2).val:=⟨(N*2).ne_zero⟩
local instance : PseudoMetricSpace (XuGap.ActualGeneratedSeedGeometry851.NativeSite M.val):=
  XuGap.ActualGeneratedSeedGeometry851.nativeCoarseMetric M.val
local notation "F" => RegisteredFace (N*2).val
local notation "B" => RegisteredBond M.val
local notation "C" => RegisteredFace M.val
local notation "K" => RegisteredFirstComplement N M
local notation "X" => Input (n:=(N*2).val)(m:=M.val)(F:=F)(B:=B)(C:=C)(K:=K)
local notation "R" => AffineSlot F B ActualFirstSignedChannel432
variable (A:ActualFirstHeldPhysicalCoordinates N I R)
variable (L J:ℕ)(cutN:Paper.Lattice N)(cutOut:Paper.Lattice M)
variable (T:ActualFirstSharedProtectedSiteTable432 N M L J (I:=P))
variable (hL:0<L)(hNM:N.val=L*M.val)
local notation "Box" => (Fin 4→Fin L)
local instance : Nonempty Box:=⟨fun _=>⟨0,hL⟩⟩
variable {TagA TagB:Type*}[Fintype TagA][Nonempty TagA][Fintype TagB][Nonempty TagB]
variable (axialDecode:Site M.val→TagA→P×FrameOrder)
variable (member:Link M.val→TagB→P)(decode:Link M.val→(Fin J→Box)→TagB)
variable (δF δQ Cn:ℝ)
open XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualChosenSeedSector851
  XuGap.ActualOwnerNativeAnchorAffineBind851 XuGap.ActualInnerUnionReserve851
  XuGap.NativeSchwartz
local notation "H" => ActualFirstSignedChannel432



variable (hard:ActualHardRowConstants)(soft:ActualFirstSoftConstants)
    (step:ActualOrdinaryHistoryStep)(v:ActualPhysicalRowScalars)(W:Config M.val)
    (a:Site M.val→TagA)(b:Link M.val→TagB)(hδ:δQ≤1)(rad:ℕ)
local notation "Raw" => actualFirstHeldRawTaggedInput432 A L J cutN cutOut T hL hNM
  axialDecode member decode δF δQ Cn hard soft step v W a b hδ rad
local notation "Copy" => actualFirstHeldCopiedTaggedInput432 A L J cutN cutOut T hL hNM
  axialDecode member decode δF δQ Cn hard soft step v W a b hδ rad

/-- Independent explicit expression for the one original copied bank.
This is the actual nested copy from W, on both copied gauge slots.
The actual chart constructor uses this W-derived copy before the
selected rows and windows are formed. -/
def actualFirstCopiedBankFromPhysicalW432 : H→X :=
  let Uc:=actualNativeFieldToPaper (N*2) A.cut
    (actualFirstCompoundNativeCopy432 L A.cut cutN W)
  actualFirstRawTaggedAllChannelInput432 N M L J cutN A.cut cutOut
    T hL hNM axialDecode member decode δF δQ Cn
    hard soft step v Uc Uc (actualNativeFieldToPaper M cutOut W) a b hδ rad

theorem actualFirstCopiedBankFromPhysicalW_agrees432
    (hCopy:A.Ubar=actualFirstCompoundNativeCopy432 L A.cut cutN W):
    Copy=actualFirstCopiedBankFromPhysicalW432 A L J cutN cutOut T hL hNM
      axialDecode member decode δF δQ Cn hard soft step v W a b hδ rad := by
  unfold actualFirstHeldCopiedTaggedInput432 actualFirstCopiedBankFromPhysicalW432
  rw [hCopy]

/-- Copy and raw use the exact same fixed registered labels, despite
having different group values and possibly different local likelihood. -/
theorem actualFirstHeldRawCopiedSites432
    (Sf:Finset F)(Sn:Finset B)(Bad:Finset (NativeSite M.val))(z:A.used→ℝ):
    firstGeneratedSeedSites N M L A.cut cutN Copy actualFirstIdentityChannel432 id Sf Sn Bad =
      firstGeneratedSeedSites N M L A.cut cutN (Raw z) actualFirstIdentityChannel432 id Sf Sn Bad := by
  apply actualFirstSeedSitesShapeAgreement432
  · intro p; exact ⟨rfl,rfl,rfl⟩
  · intro p; exact ⟨rfl,rfl,rfl⟩
  · intro b; rfl
  · intro b; rfl

/-- The same physical selected potential masks are evaluated on the
fixed copied chart and unchanged chosen seed sites. Actual NoInner
follows from the compound parent potential radius, not a Boolean premise. -/
theorem actualFirstHeldOwnerGeometryNoInner432
    (Sf:Finset F)(Sn:Finset B)(Bad:Finset(NativeSite M.val))
    (r b0:ℝ)(hb:2*r≤10*r-b0)(tree:FineLink N→Bool)
    (potF:H→F→Finset(FineLink N))(potB:H→B→Finset(FineLink N))
    (hPotF:∀h f e,e∈potF h f→
      dist (actualFirstRawSignedPhysicalOrientedAnchor432 N M L cutN A.cut (cutN+1) h f)
        (compoundNativeParent N M L cutN e.1)≤b0)
    (hPotB:∀h b e,e∈potB h b→
      dist (actualOldSignedCoarseAnchor432 cutOut h b.1)
        (compoundNativeParent N M L cutN e.1)≤b0):
    let G:=actualFirstHeldMandatoryPhysicalGeometry432 A L cutN cutOut Copy Sf Sn Bad r tree potF potB
    ∀ owner h p,actualInnerUnionMask G.sites G.r owner (G.affine h p)=true→G.selected h p=false := by
  intro G owner h p hi
  rcases p with ⟨f,i,c⟩|⟨b,c⟩
  · exact actualCompoundSelectedNoInner N M L G.sites cutN r b0 hb tree (potF h)
      (G.fine h) (hPotF h) owner f hi
  · exact actualCompoundSelectedNoInner N M L G.sites cutN r b0 hb tree (potB h)
      (G.noise h) (hPotB h) owner b hi

/-- All mandatory numeric values are the actual held V0, not re-evaluated
from a separate field or independent auxiliary mean. -/
theorem actualFirstHeldMandatoryPhysicalValueRebind432
    (D:ActualFirstHeldDeterminantInputs432 N M (Seed:=Seed)(H:=H)(Z:=A.used→ℝ))
    (sg:ℂ)(regular:Finset (Link (N*2).val))(Sf:Finset F)(Sn:Finset B)
    (selectedK:Finset KL)(originalSupport:KL→Finset (NativeSite (N*2).val))
    (χ:ℝ→ℝ)(δ W0:ℝ)
    (chart haarExtension:Link (N*2).val→(Fin 3→ℝ)→ℝ)(z:A.used→ℝ):
    let V0:=actualFirstHeldMandatoryPhysicalPrValues432 A L J cutN cutOut T hL hNM
      axialDecode member decode δF δQ Cn hard soft step v W a b hδ rad D sg regular
      Sf Sn selectedK originalSupport χ δ W0 chart haarExtension
    (∀h,V0.rows z h=(Raw z h).eval) ∧
    (∀h p,V0.cur z h p=weightedPhysicalAffine (1/384:ℝ)
        (actualFirstHeldUnweightedFine432 A z h) (actualFirstHeldUnweightedNoise432 A z h) p) ∧
    (∀h p,V0.mean z h p=weightedPhysicalAffine (1/384:ℝ)
        (actualFirstHeldUnweightedMeanFine432 A h) (actualFirstHeldUnweightedMeanNoise432 A h) p) := by
  intro V0
  exact ⟨fun _=>rfl,
    fun h p=>(actualFirstHeldWeightedCurrent432 A z h p).symm,
    fun h p=>(actualFirstHeldWeightedMean432 A h p).symm⟩

end Step17Source.Occupied.Marked
