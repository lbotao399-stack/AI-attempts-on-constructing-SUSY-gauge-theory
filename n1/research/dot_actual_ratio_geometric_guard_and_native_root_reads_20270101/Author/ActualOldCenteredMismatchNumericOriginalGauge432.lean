import ActualOldCenteredMismatchNumericFromWeakBall432
import ActualOldRegisteredGaugeAbsoluteReturn432
import ActualOldRawLocalGaugeTaggedPredictor432

/-! The original actual physical mismatch in the original gauge,
using one genuine proof-only local common weak gauge with no
numerical hSmall, hTransfer or gauge-covariance callback. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Reindex
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualPhysicalFlatSymbolEntry851
  XuGap.ActualNativeCurvatureChord851 XuGap.ActualRepairPathCompatibility851
  XuGap.ActualPhysicalRowsBuild851 XuGap.ActualU1GaugeAdmissionU01
  XuGap.ActualSixPhysicalRows851 XuGap.ActualPhysicalRowPriceBinding851
  XuGap.ActualOldReverseRawTaggedPredictor432 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualReplicaPlaquette851 XuGap.ActualFrameRowMinimizer851
noncomputable section
open scoped BigOperators Matrix
variable {N M:ℕ+}{I:Type}[Fintype I][Nonempty I][DecidableEq I]
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local notation "F" => RegisteredFace N.val
local notation "C" => RegisteredFace M.val
local notation "B" => RegisteredBond M.val
variable (steps:List ActualOrdinaryHistoryStep){step:ActualOrdinaryHistoryStep}(row:ActualOrdinaryRowConstants)
local notation "S" => actualOldDiagonalHistory432 steps
local notation "O" => actualOrdinaryPoleStep S step
variable {hNM:N.val=step.L*M.val}{cutF:Paper.Lattice N}{V:Config M.val}
variable (T:ActualOldOrdinarySharedReferenceTable432 (I:=I) step hNM cutF V)
local notation "P" => T.sites actualFirstIdentityChannel432
variable (cutC:Paper.Lattice M)
variable {TagA TagB:Type*}[Fintype TagA][Nonempty TagA][Fintype TagB][Nonempty TagB]
local notation "Box" => Fin 4→Fin step.L
local instance : Nonempty Box:=⟨fun _=>⟨0,step.hL⟩⟩
variable (axialDecode:Site M.val→TagA→I×FrameOrder)
variable (member:Link M.val→TagB→I)(decode:Link M.val→(Fin step.J→Box)→TagB)
variable (δF δQ Cn:ℝ)(hδQ:δQ≤1)
local notation "G0" => actualOldRawSharedLiftPredictorGeometry432 T axialDecode member decode δF δQ Cn
variable (U Ubar:Config N.val)(W:Config M.val)(a:Site M.val→TagA)(b:Link M.val→TagB)
local notation "Q" => rawPredictor432 G0 U a b hδQ
variable (v:ActualPhysicalRowScalars)(R Rf Rc:ℕ)
local notation "X" => registeredOrdinaryInput S step row v U Ubar W Q R
local notation "M0" => actualOldUncutFlatM432 (N:=N) (M:=M) steps step row
local notation "Ell0" => actualOldUncutFlatFineEll432 (N:=N) steps row
variable (η Kf Kn Kcomp Kfine Kcoarse δ:ℝ)(hδ:0≤δ)
variable (A:ActualOldFourierContourRateReceipts432 S step row η Kf Kn Kcomp Kfine Kcoarse)
variable (Fweak:Finset (Link N.val))(Cweak:Finset (Link M.val))
local notation "Af" => actualOldCenteredFineSine432 step.L cutF U Fweak
local notation "Bc" => actualOldCenteredCoarseSine432 cutC W Cweak
local notation "data" => actualOldCenteredSharedStationaryData432 T cutC
local notation "e0" => actualOldUncutCenteredFlatFineLinear432 steps step row data cutF cutC Af Bc
local notation "eC" => actualOldUncutCenteredFlatCoarseLinear432 steps step row cutC Bc
variable (hRf:Rf≤R)(hRc:Rc≤R/step.L)(hodd:step.L%2=1)(hκ:0<step.κ)
variable (hMf:∀r:MidResidue step.L,ActualOldFourierSymbolReceipt432
  (restrictActualRealMomentum (actualOrdinaryMfCell S step row (actualCenteredMidResidue step.L r))))
variable (hMn:ActualOldFourierSymbolReceipt432 (restrictActualRealMomentum (actualOrdinaryMn S step row)))
variable (hellF:ActualOldFourierSymbolReceipt432
  (restrictActualRealMomentum (actualEllSymbol S row.σfine row.cdfine row.fineRoot)))
variable (hellC:ActualOldFourierSymbolReceipt432
  (restrictActualRealMomentum (actualEllSymbol O row.σout row.cdout row.outRoot)))
variable (linearBank:∀a:HistAlias M.val,ActualOldMeshLinearTransferInputs432 steps step row a)
variable (read:ActualOrdinaryJointPatchRead432 step data cutF)
variable (K:ℕ)(hL:step.L≤K)(hinj:Function.Injective P.lift)
variable (hsmall:25*(K:ℝ)*δ<1)(hpassF:3*(K:ℝ)*δ<δF)(hpassQ:(25*(K:ℝ)*δ)^2/2<δQ)
variable (hFweak:∀f∈Fweak,chord (U f)≤δ)(hCweak:∀f∈Cweak,chord (W f)≤δ)
variable (rev:FrameOrder≃FrameOrder)

local notation "G" => actualOldGeometricRootCap432 η
local notation "Kdb" => (Fintype.card HistDoubledTwo:ℝ)
local notation "Kpl" => (Fintype.card HistTwo:ℝ)
local notation "CM" => 3*Kdb*Kf*(step.L:ℝ)^2*G+3*4*Kn*G
local notation "DFm" => actualOldWeakMixedCap432 η Kf δ step.L Rf
local notation "DNm" => actualOldWeakSameCap432 η Kn δ Rc
local notation "DM" => 3*Kdb*(step.L:ℝ)^4*DFm+3*4*DNm
local notation "CF" => 3*Kpl*Kfine*G
local notation "CC0" => 3*Kpl*Kcoarse*G
local notation "DF" => 3*Kpl*actualOldWeakSameCap432 η Kfine δ Rf
local notation "DC" => 3*Kpl*actualOldWeakSameCap432 η Kcoarse δ Rc
local notation "E0" => (Real.sqrt row.cdfine+CF)*(4*δ)+(Real.sqrt step.κ)*(1+5*(K:ℝ))*δ
local notation "R0" => Real.sqrt row.cdfine*(8*δ^2)+CF*(8*δ^2)+DF*(4*δ)+
  (Real.sqrt step.κ)*(875*(K:ℝ)^2+38*K)*δ^2
local notation "P0" => Real.sqrt row.cdout*(8*δ^2)+CC0*(8*δ^2)+DC*(4*δ)



variable (D:ℕ)(hD:3*R+4*K+10≤D)(g:Site M.val→SU2)
local notation "gf"=>fun x:Site N.val=>g(physicalParent (m:=M.val) step.L x)
local notation "UG"=>actualOldLocalGaugeField432 gf U
local notation "UBG"=>actualOldLocalGaugeField432 gf Ubar
local notation "WG"=>actualOldLocalGaugeField432 g W
local notation "QG"=>rawPredictor432 G0 UG a b hδQ
local notation "XG"=>registeredOrdinaryInput S step row v UG UBG WG QG R
local notation "FW" q=>actualOldFineParentWeakSet432 (N:=N) step.L (toNativeSite q.1) D
local notation "CW" q=>actualOldCoarseWeakSet432 (M:=M) (toNativeSite q.1) D

theorem actualOldCenteredMismatchNumericOriginalGauge432(q:C)(k:Fin 2)(c:Fin 3)
    (hUnique:∀y:Site M.val,rawSiteOK432 G0 UG y→∀f:I→SU2,
      f(G0.root y)=1→(∀h:I→SU2,totalCost (rawPair432 G0 UG y)
        (actualOldUniformReference432 FrameOrder) f≤totalCost (rawPair432 G0 UG y)
        (actualOldUniformReference432 FrameOrder) h)→f=rawRootedMin432 G0 UG y)
    (hRaw:∀e∈FW q,chord (UG e)≤δ)
    (hCopy:∀e∈FW q,chord (UBG e)≤δ)
    (hHeld:∀e∈CW q,chord (WG e)≤δ)
    (hLift:∀i:I,(canonicalRoute (P.lift i)).length≤K)
    (hPair:∀i j o,(actualOrderedLiftRoute o (P.lift j-P.lift i)).length≤K)
    (hRoot:∀i o,(actualOrderedLiftRoute o (P.lift i)).length≤K)
    (hReverse:∀c:Fin 3,∀p:BC B,XG.M (.inr p) (q,k,c)≠0→
      ∀y∈({p.1.1,advance p.1.1 p.1.2}:Finset (Site M.val)),∀i j o,
        rawPair432 G0 UG y j i (rev o)=(rawPair432 G0 UG y i j o)⁻¹)
    (hSelf:∀c:Fin 3,∀p:BC B,XG.M (.inr p) (q,k,c)≠0→
      ∀y∈({p.1.1,advance p.1.1 p.1.2}:Finset (Site M.val)),∀i o,rawPair432 G0 UG y i i o=1)
    (hMember:∀p:BC B,∀d:ActualFirstVariableOffsetChoice step.L step.J,
      member p.1 (decode p.1 d)=P.member d):
    |(X.Mᵀ*ᵥeAll X.eval) (q,k,c)-X.eval.coarse(q,k,c)|≤3*(DM*E0+CM*R0+P0):=by
  have hQ:QG=actualOldLocalGaugeField432 g Q:=by
    have h:=actualOldRawGaugeTaggedPredictor432 T axialDecode member decode δF δQ Cn U gf a b hδQ hUnique
    simpa [fineCenterParent] using h
  apply actualOldRegisteredMismatchGaugeReturn432 steps step row hNM v U Ubar W Q R g q k
    (DM*E0+CM*R0+P0) (by positivity) _ c
  intro d
  rw [←hQ]
  exact actualOldCenteredMismatchNumericFromWeakBall432 steps row T cutC axialDecode member decode
    δF δQ Cn hδQ UG UBG WG a b v R Rf Rc η Kf Kn Kcomp Kfine Kcoarse δ hδ A
    hRf hRc hodd hκ hMf hMn hellF hellC linearBank read K hL hinj hsmall hpassF hpassQ rev
    D hD (q,k,d) hRaw hCopy hHeld hLift hPair hRoot (hReverse d) (hSelf d) (fun p _=>hMember p)

end
end Step17Source.Occupied.Marked
