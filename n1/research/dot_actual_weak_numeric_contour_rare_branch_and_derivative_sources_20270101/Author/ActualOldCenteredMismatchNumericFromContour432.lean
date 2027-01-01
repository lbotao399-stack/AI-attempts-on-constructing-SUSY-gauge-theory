import ActualOldCenteredSineE1RowReceipt432
import ActualOldCenteredDefectNumericFromContour432

/-! Literal original old six-row mismatch at one tested coarse
coordinate. The raw Q is the actual tagged predictor, the flat
comparator uses one true common-gauge local sine zero extension
and the SAME actual T original centered patch. All numerical
C0,D0,E0,R0,P0 are computed from the actual contour and physical
row sources; physical M0^T e0=e0c is the actual full DFT. Source only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Reindex
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualPhysicalFlatSymbolEntry851
  XuGap.ActualNativeCurvatureChord851 XuGap.ActualRepairPathCompatibility851
  XuGap.ActualPhysicalRowsBuild851 XuGap.ActualU1GaugeAdmissionU01
  XuGap.ActualSixPhysicalRows851 XuGap.ActualPhysicalRowPriceBinding851
  XuGap.ActualOldReverseRawTaggedPredictor432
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

structure ActualOldMismatchRawBondPhysicalRead432(e:Link M.val):Prop where
  pairReverse:∀y∈({e.1,advance e.1 e.2}:Finset (Site M.val)),∀i j o,
    rawPair432 G0 U y j i (rev o)=(rawPair432 G0 U y i j o)⁻¹
  pairSelf:∀y∈({e.1,advance e.1 e.2}:Finset (Site M.val)),∀i o,rawPair432 G0 U y i i o=1
  pairLength:∀y∈({e.1,advance e.1 e.2}:Finset (Site M.val)),∀i j o,(G0.pairPath y i j o).length≤K
  rootLength:∀y∈({e.1,advance e.1 e.2}:Finset (Site M.val)),∀i o,(G0.rootPath y i o).length≤K
  pairInside:∀y∈({e.1,advance e.1 e.2}:Finset (Site M.val)),∀i j o,∀f∈actualRouteReads
    (G0.site y i) (G0.pairPath y i j o),f∈Fweak
  rootInside:∀y∈({e.1,advance e.1 e.2}:Finset (Site M.val)),∀i o,∀f∈actualRouteReads
    (G0.site y (G0.root y)) (G0.rootPath y i o),f∈Fweak
  lineInside:∀j:TagB,∀f∈actualRouteReads (G0.site e.1 (G0.sampleLeft e j))
    (List.replicate step.L (.inl e.2)),f∈Fweak
  coarseInside:e∈Cweak
  memberEq:∀d:ActualFirstVariableOffsetChoice step.L step.J,member e (decode e d)=P.member d

structure ActualOldMismatchFineRowRead432(p:FC F):Prop where
  own:∀e∈actualRouteReads p.1.1
    (physicalPlaquetteRoute (orderedFaceAxis p.1.2 0) (orderedFaceAxis p.1.2 1)),e∈Fweak
  path:∀z:LiftVector,(canonicalRoute z).length≤Rf→
    ∀e∈actualRouteReads p.1.1 (canonicalRoute z),e∈Fweak
  secondary:∀q:F×Fin 3,X.ell (p.1,p.2.2) q≠0→∀e∈actualRouteReads q.1.1
    (physicalPlaquetteRoute (orderedFaceAxis q.1.2 0) (orderedFaceAxis q.1.2 1)),e∈Fweak

structure ActualOldMismatchCoarseRowRead432(p:CC C):Prop where
  own:∀e∈actualRouteReads p.1.1
    (physicalPlaquetteRoute (orderedFaceAxis p.1.2 0) (orderedFaceAxis p.1.2 1)),e∈Cweak
  path:∀z:LiftVector,(canonicalRoute z).length≤Rc→
    ∀e∈actualRouteReads p.1.1 (canonicalRoute z),e∈Cweak
  secondary:∀q:C×Fin 3,X.ellc (p.1,p.2.2) q≠0→∀e∈actualRouteReads q.1.1
    (physicalPlaquetteRoute (orderedFaceAxis q.1.2 0) (orderedFaceAxis q.1.2 1)),e∈Cweak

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

theorem actualOldCenteredMismatchNumericFromContour432(q:CC C)
    (hFineCol:actualOldPhysicalMixedColWeak432 step Ubar Rf δ q.1.1)
    (hCoarseCol:actualOldPhysicalSameColWeak432 W Rc δ q.1.1)
    (hFine:∀p:FC F,X.M (.inl p) q≠0→
      ActualOldMismatchFineRowRead432 steps row T cutC axialDecode member decode δF δQ Cn hδQ
        U Ubar W a b v R Rf Fweak p)
    (hNoise:∀p:BC B,X.M (.inr p) q≠0→
      ActualOldMismatchRawBondPhysicalRead432 T axialDecode member decode δF δQ Cn U Fweak Cweak K rev p.1)
    (hCoarse:ActualOldMismatchCoarseRowRead432 steps row T cutC axialDecode member decode δF δQ Cn hδQ
        U Ubar W a b v R Rc Cweak q)
    (hAllPair:∀e:Link M.val,∀i j o,
      ((actualOrderedFrameTable (T.bond actualFirstIdentityChannel432 e).rootL P.lift
        (T.bond actualFirstIdentityChannel432 e).σL).pair i j o).length≤K∧
      ((actualOrderedFrameTable (T.bond actualFirstIdentityChannel432 e).rootR P.lift
        (T.bond actualFirstIdentityChannel432 e).σR).pair i j o).length≤K):
    |(X.Mᵀ *ᵥ eAll X.eval) q-X.eval.coarse q|≤DM*E0+CM*R0+P0:=by
  have hMCol:∑p:InputRow F B,|X.M p q|≤CM:=by
    rw [Fintype.sum_sum_type]
    exact add_le_add
      ((actualOldPhysicalMfColReceipt432 S step row v U Ubar W Q R hNM q).trans
        (actualOldMixedFourierColMomentCap432 S step row η Kf A.ηpos A.fineNonneg A.mf R _))
      ((actualOldPhysicalMnColReceipt432 S step row v U Ubar W Q R q).trans
        (actualOldSameFourierColMomentCap432 _ η Kn A.ηpos A.noiseNonneg A.mn (R/step.L) _))
  have hMDiff:∑p:InputRow F B,|X.M p q-M0 p q|≤DM:=by
    rw [Fintype.sum_sum_type]
    exact add_le_add
      (actualOldWeakPhysicalMfCol432 steps step row v U Ubar W Q R Rf
        η Kf Kn Kcomp Kfine Kcoarse δ hδ A hNM hRf q hFineCol)
      (actualOldWeakPhysicalMnCol432 steps step row v U Ubar W Q R Rc
        η Kf Kn Kcomp Kfine Kcoarse δ hδ A hRc q hCoarseCol)
  have hFlat:∀p:InputRow F B,|e0 p|≤E0:=by
    intro p
    rcases p with f|e
    · rw [actualOldCenteredFineE1PhysicalSplit432 steps step row U cutF cutC Fweak Cweak W data hellF]
      by_cases hf:f.2.1=0
      · rw [if_pos hf,abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)]
        exact (mul_le_mul_of_nonneg_left
          (actualOldCenteredFineSineCurlGlobalBound432 step.L cutF U Fweak δ hδ hFweak f.1 f.2.2)
          (Real.sqrt_nonneg _)).trans (by positivity)
      · rw [if_neg hf]
        have hb:=actualOldUncutFlatSameLevelRowCap432
          (restrictActualRealMomentum (actualEllSymbol S row.σfine row.cdfine row.fineRoot))
          η Kfine A.ηpos A.ellFineNonneg A.ellFine f.1.1 f.1.2 f.2.2
        unfold Matrix.mulVec dotProduct
        calc
          _≤∑j:F×Fin 3,|Ell0 (f.1,f.2.2) j|*(4*δ):=by
            apply (Finset.abs_sum_le_sum_abs _ _).trans
            apply Finset.sum_le_sum
            intro j _
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_left (actualOldCenteredFineSineCurlGlobalBound432
              step.L cutF U Fweak δ hδ hFweak j.1 j.2) (abs_nonneg _)
          _≤CF*(4*δ):=by rw [←Finset.sum_mul];exact mul_le_mul_of_nonneg_right
            (by simpa [actualOldUncutFlatFineEll432,Fintype.sum_prod_type] using hb) (by positivity)
          _≤E0:=by positivity
    · unfold actualOldUncutCenteredFlatFineLinear432 actualOldOrdinaryStationaryReferenceE1
      rw [abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)]
      exact (mul_le_mul_of_nonneg_left
        (actualOldCenteredSineNoiseGlobalBound432 T cutC U W Fweak Cweak e.1 e.2 K δ hδ hL
          hFweak hCweak hinj (fun i j o=>(hAllPair e.1 i j o).1) (fun i j o=>(hAllPair e.1 i j o).2))
        (Real.sqrt_nonneg _)).trans (by positivity)
  have hLocal:∀p:InputRow F B,X.M p q≠0→|eAll X.eval p-e0 p|≤R0:=by
    intro p hp
    rcases p with f|e
    · let h:=hFine f hp
      exact (actualOldCenteredFineE1LocalReceipt432 steps step row v U Ubar W Q R Rf
        η Kf Kn Kcomp Kfine Kcoarse δ hδ A cutF cutC Fweak Cweak data hellF hRf f
        hFweak h.own h.path h.secondary).trans (by positivity)
    · let h:=hNoise e hp
      have hn:=actualOldCenteredSineActualNoiseLocal432 T cutC axialDecode member decode δF δQ Cn
        U W Fweak Cweak a b hδQ e.1 e.2 K δ hδ hsmall hpassF hpassQ hL rev
        h.pairReverse h.pairSelf h.pairLength h.rootLength hFweak hCweak
        h.pairInside h.rootInside h.lineInside h.coarseInside hinj h.memberEq
      change |Real.sqrt step.κ*curvature (W e.1*(Q e.1)⁻¹) e.2-
        Real.sqrt step.κ*actualOrdinaryStationaryNoise1 step data cutF Af Bc _|≤_
      rw [←mul_sub,abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)]
      exact (mul_le_mul_of_nonneg_left hn (Real.sqrt_nonneg _)).trans (by positivity)
  have hC:|X.eval.coarse q-eC q|≤P0:=
    actualOldCenteredCoarseE1LocalReceipt432 steps step row v U Ubar W Q R Rc
      η Kf Kn Kcomp Kfine Kcoarse δ hδ A cutC Cweak hRc q hCweak hCoarse.own hCoarse.path hCoarse.secondary
  exact actualOldCenteredPhysicalMismatchFromSource432 steps step row X cutF cutC Af Bc
    hNM hodd hκ hMf hMn hellF hellC linearBank P.lift P.r0
    (actualOldCenteredSharedPatchOrder432 T cutC) (actualOldCenteredSharedCover432 T)
    read q CM E0 DM R0 P0 (by positivity) (by positivity) hMCol hMDiff hFlat hLocal hC

end
end Step17Source.Occupied.Marked
