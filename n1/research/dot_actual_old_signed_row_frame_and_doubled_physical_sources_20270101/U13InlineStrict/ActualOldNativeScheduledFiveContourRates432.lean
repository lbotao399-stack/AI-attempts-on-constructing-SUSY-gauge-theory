import ActualOldContourRateCoreUnified432
import ActualOldNativeScheduledNBoxPriceFromRoot432
import ActualOldNativeMfUniformCellFourierDecay432
import ActualOldNativeMfUniformWidthPositive432
import ActualOldNativeMfUniformFourierReceipt432
import ActualOldNativeMnUniformFourierReceipt432
import ActualOldUniformEllCoverRetry432

/-! Actual scheduled common before-L Fourier rate/caps for all five
original ordinary physical blocks. Fine mixed actual L^-2
coefficient, separate raw/frozen ell, and true outgoing N/ell row. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualPhysicalFlatSymbolEntry851
open scoped BigOperators Matrix
open Set MeasureTheory

def actualOldNativeScheduledMfWidth432(J K:ℕ)(κmin D:ℝ):ℝ:=
  let row:=actualOldNativeC3CompleteScheduledRow432 J K κmin D
  actualOldNativeMfUniformWidth432 J K κmin row.σfine row.σout row.γ3 row.complementRoot

def actualOldNativeScheduledMnWidth432(J K:ℕ)(κmin D:ℝ):ℝ:=
  let row:=actualOldNativeC3CompleteScheduledRow432 J K κmin D
  actualOldNativeMnUniformWidth432 J K κmin row.σout row.γ3 row.complementRoot

def actualOldNativeScheduledNWidth432(J K:ℕ)(κmin D:ℝ):ℝ:=
  min (actualOldNativeScheduledMnWidth432 J K κmin D) (actualOldNativeC3ContourWidth432 J K κmin D)

def actualOldNativeScheduledOutEllRow432(J K:ℕ)(κmin D:ℝ):ActualOrdinaryRowConstants:=
  let row:=actualOldNativeC3CompleteScheduledRow432 J K κmin D
  actualOldHistAdjacentRowConstants432 K K κmin row.σout row.σout row.γ3 row.complementRoot

def actualOldNativeScheduledFiveRate432(J K:ℕ)(κmin D:ℝ):ℝ:=
  min (actualOldNativeScheduledMfWidth432 J K κmin D)
    (min (actualOldNativeScheduledNWidth432 J K κmin D)
      (min (actualOldHistUniformContourWidth432 J κmin (actualOldNativeC3CompleteScheduledRow432 J K κmin D))
        (actualOldHistUniformContourWidth432 K κmin (actualOldNativeScheduledOutEllRow432 J K κmin D))))/4

def actualOldNativeScheduledMfCap432(J K:ℕ)(κmin D:ℝ):ℝ:=
  let row:=actualOldNativeC3CompleteScheduledRow432 J K κmin D
  let w:=actualOldNativeScheduledMfWidth432 J K κmin D
  Real.exp (2*w)*actualOldNativeMfUniformConstant432 J K κmin row.σfine row.σout row.γ3 w row.complementRoot*
    (∑'q:ℤ,actualHistIntegerWeight432 q)^4

def actualOldNativeScheduledMnCap432(J K:ℕ)(κmin D:ℝ):ℝ:=
  let row:=actualOldNativeC3CompleteScheduledRow432 J K κmin D
  actualOldNativeMnUniformConst432 K κmin row.σout row.γ3 row.complementRoot

def actualOldNativeScheduledNCap432(J K:ℕ)(κmin D:ℝ):ℝ:=
  let row:=actualOldNativeC3CompleteScheduledRow432 J K κmin D
  let JJ:=actualOldNativeNOutgoingJCap432 K κmin row.σout row.γ3 row.complementRoot
  let HI:=actualOldHistUniformModifiedInvEntryConst432 K κmin row.σout
  let E:=actualOldHistUniformDEntry432
  let A:=actualOldNativeC3RootEntryCap432 J K κmin D
  1+36*JJ^2*HI+144*A*E*HI*JJ

theorem actualOldNativeScheduledFiveContourRates432
    (J:ℕ)(steps:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)
    (hA:ActualHistUniformAdmission432 J steps)(hJ:1≤J)
    (hOdd:step.L%2=1)(hL:3≤step.L)(hK:4≤step.J)(hJK:step.J≤J)(hKJ:J≤step.J+1)
    (κmin:ℝ)(hmin:0<κmin)(hκ:∀s∈steps,κmin≤s.κ)(hκs:κmin≤step.κ)
    (D:ℝ)(hD:0≤D)
    (hDen:∀ε:ℤ,ε=1 ∨ ε= -1→∀a:Fin 4,∀p:HistMomentum,‖p‖≤6→
      ‖(((ε:ℂ)*Complex.I*(∫t in (0:ℝ)..1,Complex.exp ((ε:ℂ)*Complex.I*(t:ℂ)*p a))))⁻¹‖≤D)
    (hBlock:actualOldNativeC3BlockSquareThreshold432 J κmin D≤(step.L:ℝ)^2):

    let row:=actualOldNativeC3CompleteScheduledRow432 J step.J κmin D
    ActualOldFourierContourRateReceipts432 (actualOldDiagonalHistory432 steps) step row
      (actualOldNativeScheduledFiveRate432 J step.J κmin D)
      (actualOldNativeScheduledMfCap432 J step.J κmin D)
      (actualOldNativeScheduledMnCap432 J step.J κmin D)
      (actualOldNativeScheduledNCap432 J step.J κmin D)
      (actualOldHistUniformEllCap432 J κmin row)
      (actualOldHistUniformEllCap432 step.J κmin (actualOldNativeScheduledOutEllRow432 J step.J κmin D)):=by
  let K:=step.J
  let σ:=actualOldNativeC3StageSigma432 J κmin D
  let σ':=actualOldNativeC3StageSigma432 K κmin D
  let γ:=actualOldNativeC3ScheduledGamma432 J K κmin D
  let B:=actualOldNativeC3ScheduledRootBounds432 J K κmin D
  let row:=actualOldNativeC3CompleteScheduledRow432 J K κmin D
  let next:=actualOldNativeScheduledOutEllRow432 J K κmin D
  let S:=actualOldDiagonalHistory432 steps
  let O:=actualOrdinaryPoleStep S step
  let wF:=actualOldNativeScheduledMfWidth432 J K κmin D
  let wM:=actualOldNativeScheduledMnWidth432 J K κmin D
  let v:=actualOldNativeC3ContourWidth432 J K κmin D
  let wN:=actualOldNativeScheduledNWidth432 J K κmin D
  let wE:=actualOldHistUniformContourWidth432 J κmin row
  let wC:=actualOldHistUniformContourWidth432 K κmin next
  let η:=actualOldNativeScheduledFiveRate432 J K κmin D
  let Cf:=actualOldNativeScheduledMfCap432 J K κmin D
  let Cm:=actualOldNativeScheduledMnCap432 J K κmin D
  let Cn:=actualOldNativeScheduledNCap432 J K κmin D
  let Ce:=actualOldHistUniformEllCap432 J κmin row
  let Cc:=actualOldHistUniformEllCap432 K κmin next
  have hσ:0≤σ:=(actualOldNativeC3StageSigmaPositive432 J κmin D).le
  have hσ':0≤σ':=(actualOldNativeC3StageSigmaPositive432 K κmin D).le
  have hK1:1≤K:=by dsimp [K];omega
  have hAO:ActualHistUniformAdmission432 K (steps++[step]):=
    actualHistUniformAdmissionSnoc432 J steps step hA hOdd hL hK hJK hKJ
  have hκO:∀s∈steps++[step],κmin≤s.κ:=by
    intro s hs
    rcases List.mem_append.mp hs with hs|hs
    · exact hκ s hs
    · have he:s=step:=by simpa using hs
      subst s;exact hκs
  have hRoot:=actualOldNativeC3ScheduledRootCell432 J steps step hA hJ hOdd hL hK hJK hKJ
    κmin hmin hκ hκs D hD hDen hBlock
  have hv:0<v:=hRoot.1
  let I:HistThree:=⟨{0,1,2},by decide⟩
  have hp0:(0:HistMomentum)∈actualHistoryComplexBox432 v:=by intro i;simp;exact ⟨by positivity,hv⟩
  have hR0:0≤actualOldNativeC3RootEntryCap432 J K κmin D:=(norm_nonneg _).trans (hRoot.2.2.1 0 hp0 I I)
  have hN:=actualOldNativeScheduledNBoxPriceFromRoot432 J steps step hA hJ hOdd hL hK hJK hKJ
    κmin hmin hκ hκs D v _ hv hR0 hRoot.2.1 hRoot.2.2.1 hRoot.2.2.2
  have hwF:0<wF:=actualOldNativeMfUniformWidthPositive432 J steps step hA hJ hOdd hL hK hJK hKJ
    κmin σ σ' γ hmin hκ hκs hσ hσ' B
  have hwM:0<wM:=actualOldNativeMnUniformWidthPositive432 J K hK1 κmin σ' γ hmin hσ' B
  have hwN:0<wN:=hN.1
  have hE:=actualOldUniformEllCover432 J steps hA hJ κmin hmin hκ row
    (actualOldHistAdjacentRowFineChoice432 J K κmin σ σ' γ B hmin hσ)
  have hC:=actualOldUniformEllCover432 K (steps++[step]) hAO hK1 κmin hmin hκO next
    (actualOldHistAdjacentRowFineChoice432 K K κmin σ' σ' γ B hmin hσ')
  have hwE:0<wE:=hE.1
  have hwC:0<wC:=hC.1
  have hη:0<η:=div_pos (lt_min hwF (lt_min hwN (lt_min hwE hwC))) (by norm_num)
  have hrF:η<wF:=by
    have hh:min wF (min wN (min wE wC))≤wF:=min_le_left _ _
    change 0<min wF (min wN (min wE wC))/4 at hη
    change min wF (min wN (min wE wC))/4<wF
    linarith
  have hrN:η<wN:=by
    have hh:min wF (min wN (min wE wC))≤wN:=(min_le_right _ _).trans (min_le_left _ _)
    change 0<min wF (min wN (min wE wC))/4 at hη
    change min wF (min wN (min wE wC))/4<wN
    linarith
  have hrM:η<wM:=hrN.trans_le (min_le_left _ _)
  have hrE:η≤wE/2:=by
    have hh:min wF (min wN (min wE wC))≤wE:=(min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    change 0<min wF (min wN (min wE wC))/4 at hη
    change min wF (min wN (min wE wC))/4≤wE/2
    linarith
  have hrC:η≤wC/2:=by
    have hh:min wF (min wN (min wE wC))≤wC:=(min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    change 0<min wF (min wN (min wE wC))/4 at hη
    change min wF (min wN (min wE wC))/4≤wC/2
    linarith
  have hCf:0≤Cf:=by
    unfold Cf actualOldNativeScheduledMfCap432
    have h:=actualOldNativeMfUniformConstantNonnegative432 J K κmin σ σ' γ wF B hmin hσ hwF.le
    exact mul_nonneg (mul_nonneg (Real.exp_pos _).le h) (by positivity)
  have hCm:0≤Cm:=by unfold Cm actualOldNativeScheduledMnCap432 actualOldNativeMnUniformConst432 actualOldHistUniformDEntry432;positivity
  have hCn:0≤Cn:=hN.2.1
  change ActualOldFourierContourRateReceipts432 S step row η Cf Cm Cn Ce Cc
  refine ⟨hη,hCf,hCm,hCn,hE.2.1,hC.2.1,?_,?_,?_,?_,?_⟩
  · intro r z a b
    rw [canonicalRoute_length]
    exact actualOldNativeMfUniformCellFourierDecay432 J steps step hA hJ hOdd hL hK hJK hKJ
      κmin σ σ' γ hmin hκ hκs hσ hσ' B wF η hη hrF le_rfl
      (actualCenteredMidResidue step.L r) z (actualOldCenteredMidResidueAbs432 step.L step.hL r) a b
  · intro z a b
    unfold restrictActualRealMomentum actualPhysicalFourierCoefficient
    rw [canonicalRoute_length]
    exact actualPhysicalScalarDecayFromBox432
      (fun p=>actualOrdinaryMn S step row p a b) η wM Cm hη hrM hCm
      (fun p hp=>(actualOldNativeMnUniformDifferentiable432 J steps step hA hJ hOdd hL hK hJK hKJ
        κmin σ σ' γ hmin hκ hκs hσ' B p hp a b).differentiableWithinAt)
      (actualOldNativeMnUniformLocalSeam432 J steps step hA hJ hOdd hL hK hJK hKJ
        κmin σ σ' γ hmin hκ hκs B a b)
      (fun p hp=>actualOldNativeMnUniformEntry432 J steps step hA hJ hOdd hL hK hJK hKJ
        κmin σ σ' γ hmin hκ hκs hσ' B p hp a b) z
  · intro z a b
    unfold restrictActualRealMomentum actualPhysicalFourierCoefficient
    rw [canonicalRoute_length]
    exact actualPhysicalScalarDecayFromBox432 (fun p=>actualOrdinaryN S step row p a b) η wN Cn hη hrN hCn
      (fun p hp=>(hN.2.2.1 p hp a b).differentiableWithinAt)
      (fun p axis hp hq=>congrArg (fun M=>M a b) (hN.2.2.2.2 p axis hp hq))
      (fun p hp=>hN.2.2.2.1 p hp a b) z
  · intro z a b
    rw [canonicalRoute_length]
    exact (hE.2.2.1 z a b).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (by
        change -(wE/2)*(actualOrdinaryEllCoverLength432 z:ℝ)≤ -η*(actualOrdinaryEllCoverLength432 z:ℝ)
        exact mul_le_mul_of_nonneg_right (neg_le_neg hrE) (by positivity))) hE.2.1)
  · intro z a b
    rw [canonicalRoute_length]
    change |actualPhysicalFourierCoefficient (restrictActualRealMomentum
      (actualEllSymbol O next.σfine next.cdfine next.fineRoot)) z a b|≤_
    dsimp [O,S]
    rw [←actualOldNativeHistorySnoc432]
    exact (hC.2.2.1 z a b).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (by
        change -(wC/2)*(actualOrdinaryEllCoverLength432 z:ℝ)≤ -η*(actualOrdinaryEllCoverLength432 z:ℝ)
        exact mul_le_mul_of_nonneg_right (neg_le_neg hrC) (by positivity))) hC.2.1)

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeScheduledFiveContourRates432
