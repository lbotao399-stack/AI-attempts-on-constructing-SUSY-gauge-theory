import ActualOldNativeAllChannelCanonicalSelectedRows432
import ActualOldNativeAllChannelAnchorInject432
import OriginalActualEnergyOccurrence851

/-! Literal moving physical six-row bank of (10.9) and canonical affine
amplitudes of (10.15),(11.2) on the SAME fixed held chart. Signed raw
channel weight is 1/384 exactly once. Frozen linear contribution is
already in A.f, regular coordinate from the same selected Windows. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualReplicaPlaquette851
  XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualPhysicalRowPriceBinding851
  XuGap.ActualSixPhysicalRows851 XuGap.ActualEnergyOccurrence851
  XuGap.ActualOldReverseRawTaggedPredictor432
open Matrix
open scoped BigOperators Matrix
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096
set_option quotPrecheck false
variable {N M:ℕ+}
local instance b1HeldEnergyN31 : NeZero N.val:=⟨N.ne_zero⟩
local instance b1HeldEnergyM31 : NeZero M.val:=⟨M.ne_zero⟩
local instance b1HeldEnergyMetric31 : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
local notation "H"=>ActualOldNativeAffineChannel432
local notation "idH"=>actualOldNativeAffineIdentityChannel432
local notation "IR"=>XuGap.ActualSixPhysicalRows851.InputRow (RegisteredFace N.val) (Link M.val)
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}
variable (T:H→ActualFirstSharedProtectedSiteTable432 N M step.L step.J (I:=I))(V:Config M.val)
variable {TagA TagB:Type}[Fintype TagA][Nonempty TagA][Fintype TagB][Nonempty TagB]
local instance b1HeldEnergyNE31 : Nonempty (Fin 4→Fin step.L):=⟨fun _=>⟨0,step.hL⟩⟩
variable (axialDecode:Site M.val→TagA→I×FrameOrder)
variable (member:Link M.val→TagB→I)(decode:Link M.val→(Fin step.J→Fin 4→Fin step.L)→TagB)
variable (δF δQ Cn:ℝ)(a:Site M.val→TagA)(β:Link M.val→TagB)(hδQ:δQ≤1)
local notation "G"=>actualOldNativeRawSharedSiteGeometry432 (hNM:=hNM) (T idH) axialDecode member decode δF δQ Cn
local notation "Ubar"=>centeredReplica (n:=N.val) step.L V
variable (steps:List ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)(v:ActualPhysicalRowScalars)(cut:ℕ)
local notation "S"=>actualOldDiagonalHistory432 steps

/-- Actual moving field and its actual same Q, carried into the original
signed field chart. No independent moving predictor or selected row
re-fit. The copied value agrees with the prior exact A producer. -/
def actualOldNativeAllChannelMovingInput432 (U:Config N.val)(h:H):
    Input (n:=N.val) (m:=M.val) (F:=RegisteredFace N.val) (B:=RegisteredBond M.val)
      (C:=RegisteredFace M.val) (K:=RegisteredComplement M.val):=
  registeredOrdinaryInput S step row v
    (actualOldNativeAffineSignedField432 U h) (actualOldNativeAffineSignedField432 Ubar h)
    (actualOldNativeAffineSignedField432 V h)
    (actualOldNativeAffineSignedField432 (rawPredictor432 G U a β hδQ) h) cut

theorem actualOldNativeAllChannelMovingCopied432(h:H):
    actualOldNativeAllChannelMovingInput432 (hNM:=hNM) T V axialDecode member decode δF δQ Cn a β hδQ
      steps row v cut Ubar h=
    actualOldNativeAllChannelCopiedInput432 (hNM:=hNM) T V axialDecode member decode δF δQ Cn a β hδQ
      steps row v V cut h:=rfl

def actualOldNativeAllChannelMovingEnergy432(U:Config N.val)(h:H):
    XuGap.ActualSixPhysicalRows851.Rows (RegisteredFace N.val) (RegisteredBond M.val)
      (RegisteredFace M.val) (RegisteredComplement M.val):=
  (actualOldNativeAllChannelMovingInput432 (hNM:=hNM) T V axialDecode member decode δF δQ Cn
    a β hδQ steps row v cut U h).eval

def actualOldNativeOwnerFineAnchor432(L:ℕ)(h:H)(f:RegisteredFace N.val):NativeSite M.val:=
  nativeCenteredParent L (actualOldNativeAffineSignedSite432 h f.1)
def actualOldNativeOwnerNoiseAnchor432(h:H)(b:RegisteredBond M.val):NativeSite M.val:=
  toNativeSite (actualOldNativeAffineSignedSite432 h b.1)
def actualOldNativeOwnerCoarseAnchor432(h:H)(f:RegisteredFace M.val):NativeSite M.val:=
  toNativeSite (actualOldNativeAffineSignedSite432 h f.1)
def actualOldNativeOwnerComplementAnchor432(h:H)(k:RegisteredComplement M.val):NativeSite M.val:=
  toNativeSite (actualOldNativeAffineSignedSite432 h k.1)

theorem actualOldNativeOwnerAffineAnchorFine432(L:ℕ)(h:H)(f:RegisteredFace N.val)(i:Fin 2)(c:Fin 3):
    actualOldNativeAllChannelRowAnchor432 N M L (h,.inl (f,i,c))=
      actualOldNativeOwnerFineAnchor432 (M:=M) L h f:=rfl
theorem actualOldNativeOwnerAffineAnchorNoise432(L:ℕ)(h:H)(b:RegisteredBond M.val)(c:Fin 3):
    actualOldNativeAllChannelRowAnchor432 N M L (h,.inr (b,c))=
      actualOldNativeOwnerNoiseAnchor432 h b:=rfl

variable {Seed:Type}[Fintype Seed]
variable (sites:Seed→Finset (NativeSite M.val))(r:ℝ)(tag:Site M.val→FrameOrder)
local notation "tree"=>actualOldNativeRawLocalTreeMask432 step.L step.hL hNM tag
local notation "Win"=>actualOldOrdinaryNativeWindows432 N M step.L sites r tree
variable (UF:Config N.val)(dchart cfrozen:ℝ)(χfrozen:ℝ→ℝ)
local notation "AA"=>actualOldNativeAllChannelCanonicalSelectedRows432 (hNM:=hNM) T V axialDecode member decode
  δF δQ Cn a β hδQ steps row v cut sites r tag UF dchart cfrozen χfrozen
local notation "sf"=>actualOldNativeAffineSelectFine432 (step:=step) sites r tree cut
local notation "sb"=>actualOldNativeAffineSelectNoise432 (hNM:=hNM) T V sites r tree
local instance b1HeldEnergyAct31 : DecidableEq (ActualOldOrdinaryActiveCol432 N M step.L sites r tree):=Classical.decEq _

def actualOldNativeCanonicalSelectedParent432(h:H)(b:IR):Bool:=
  match b with
  | .inl (f,_,_)=>sf h f
  | .inr (e,_)=>sb h e

/-- Original selected affine current and mean are evaluated at exactly
the same fixed A0, including its frozen offset. Regular coordinates
are the original held coordinates (inactive extension zero). -/
def actualOldNativeCanonicalHeldAffine432
    (g:ℝ)(z:ActualOldOrdinaryActiveCol432 N M step.L sites r tree→ℝ)(h:H)(b:IR):ℝ:=
  (AA).f (h,b)+∑q:ActualOldOrdinaryNativeCol432 N,(AA).L (h,b) q*actualHeldCoordinate Win AA g z q

def actualOldNativeCanonicalMeanAffine432(h:H)(b:IR):ℝ:=
  actualOldNativeCanonicalHeldAffine432 (hNM:=hNM) T V axialDecode member decode
    δF δQ Cn a β hδQ steps row v cut sites r tag UF dchart cfrozen χfrozen 0 (fun _=>0) h b

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeAllChannelMovingCopied432
#print axioms Step17Source.Occupied.Marked.actualOldNativeOwnerAffineAnchorFine432
#print axioms Step17Source.Occupied.Marked.actualOldNativeOwnerAffineAnchorNoise432
#print axioms Step17Source.Occupied.Marked.actualOldNativeCanonicalHeldAffine432
