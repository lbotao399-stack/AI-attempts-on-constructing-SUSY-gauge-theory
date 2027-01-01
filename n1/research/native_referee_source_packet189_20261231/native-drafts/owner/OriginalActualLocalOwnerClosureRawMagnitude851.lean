import OriginalActualOwnerRawFromNative851
import OriginalActualNativeOwnerSupport851
import OriginalActualAffectedSeedLossAbsorption851
import OriginalActualFlagWitnessShare851
import OriginalActualGeneratedOwnerClosure851
import OriginalActualOwnerAllFlaggedMagnitude851

/-! Source-only strengthened original actual local (10.11) raw reserve and total flagged face magnitude. This is the single
actual physical Input/owner chain: native carry, true chosen joined seed
witnesses and path rows, affected/unaffected losses and flag incidence.
No independent hRaw, hcount, hPositive or aggregate hLoss premise.
Unlike the prior closure receiver this accepts the two genuine local
closure conclusions proved from the actual chosen seed graph, and
never a false global join claim for arbitrary assigned H2 anchors.
The quantitative actual numerical Taylor/path/Box suppliers are the
explicitly typed inputs, not presumed generated all-history here. -/
namespace XuGap.ActualLocalOwnerClosureRawMagnitude851
open ActualPhysicalRowPriceBinding851 ActualNativeCurvatureChord851 ActualSixPhysicalRows851
 ActualCompleteFineReserve851 ActualNativeReserveFromCarry851 ActualNativeOwnerFineCount851
 ActualOwnerFineFromCarry851 ActualOwnerRawFromNative851 ActualNativeOwnerRawReserve851
 ActualNativeOwnerSupport851 ActualNativeOwnerSeedCount851 ActualVeryLargeSeedPrice851
 ActualAffectedSeedLossAbsorption851 ActualOwnerSeedAbsorption851 ActualOwnerLossPartition851
 ActualFlagWitnessShare851 ActualNativeFaceSelectorBall851 ActualLocalOwnerRawSeed851
 ActualFailedSelectorWitnessPrice851 ActualOwnerAllFlaggedMagnitude851 ActualAffectedCoarseBoxPrice851
open scoped BigOperators Matrix
noncomputable section
variable {F B C K Flag:Type}[Fintype F][Fintype B][Fintype C][Fintype K]
 [DecidableEq F][DecidableEq B][DecidableEq C][DecidableEq Flag]{n m:ℕ}[NeZero n][NeZero m]
variable (X:Input (n:=n) (m:=m) (F:=F) (B:=B) (C:=C) (K:=K))

theorem actualLocalOwnerRawMagnitude (Af:Finset F)(Ab:Finset B)(Ac Aff:Finset C)(Ak:Finset K)(G:Finset Flag)
    (δf W δc Lcap Bfine Bnoise Cpath T Cf Cn Ca V E Bdef c:ℝ)(Kinc:ℕ)
    (med:C→Finset Flag)(fine:F→Finset Flag)(noise:B→Finset Flag)
    (hcd:0≤X.cd)(hκ:0≤X.κ)(hcdc:0≤X.cdc)(hbf:0≤X.bf)(ht:0<X.t)(hs:0<X.rsel)(hTc:0≤X.tc)(hfit:X.tc≤2*X.t)
    (hL:0≤Lcap)(hBf:0≤Bfine)(hBn:0≤Bnoise)(hC:0≤Cpath)(hδc:δc≤1)(hbc:X.bc≤X.cdc/8)
    (hδf:0≤δf)(hW:0<W)(hc:0≤c)
    (hell:∀ p:C,∀ a:Fin 3,∑ q:C×Fin 3,|X.ellc (p,a) q| * Real.exp (X.dc p q.1/X.rsel)≤Lcap)
    (hMf:∀ p:F,∀ i:Fin 2,∀ a:Fin 3,∑ q:CC C,|X.M (.inl (p,i,a)) q|≤Bfine)
    (hMn:∀ b:B,∀ a:Fin 3,∑ q:CC C,|X.M (.inr (b,a)) q|≤Bnoise)
    (hpreQuad:24*Bfine*carryCap X Lcap≤Real.sqrt X.cd*δf)
    (hpreLinear:12*Bfine*carryCap X Lcap*Real.sqrt X.cd≤X.bf)
    (hpreOmit:24*Bfine*carryCap X Lcap*Cpath*(nativeCountCap X+1)≤X.bf)
    (hpreNoise:24*Bnoise*carryCap X Lcap≤Real.sqrt X.κ*W)
    (hrow:∀ p:F,∀ a:Fin 3,∑ q:F×Fin 3,|X.ell (p,a) q|≤Cpath)
    (hcol:∀ q:F×Fin 3,∑ p:F×Fin 3,|X.ell p q|≤Cpath)
    (hface:Function.Injective (fun p:F=>(X.fx p,X.fμ p,X.fν p)))
    (hd:∀ p q:F,X.df p q=faceDist (fineAnchor X) p q)
    (hOwner:∀ p∈D X,p∈Af→∃ q∈S X,q∈Af ∧ p∈ball X.df q (X.rsel*Real.log (chord (X.fineGroup q)/X.t)))
    (hClosure:∀ p∈D X∩Af,∀ a:Fin 3,∀ q:F×Fin 3,
      q.1∉Af→X.t<chord (X.fineGroup q.1)→X.ell (p,a) q=0)
    (hT:0<T)(htT:X.t≤T)(hWT:W*X.t≤T)
    (hCover:G⊆((mediumSet X Ac δc).biUnion med)∪((veryFine X Af T).biUnion fine)∪((veryNoise X Ab T).biUnion noise))
    (hMed:∀ q∈mediumSet X Ac δc,(med q).card≤Kinc)
    (hFineFlag:∀ p∈veryFine X Af T,(fine p).card≤Kinc)
    (hNoiseFlag:∀ b∈veryNoise X Ab T,(noise b).card≤Kinc)
    (hCountW:c*(Kinc+1:ℝ)≤X.cd*δf^2/4)(hCountF:c*(Kinc+1:ℝ)≤X.bf/4)(hCountB:c*(Kinc+1:ℝ)≤X.κ*W^2/4)
    (hCountC:c*(Kinc+1:ℝ)*X.t^2≤X.cdc/4*X.tc^2)
    (hAff:Aff⊆Ac)(hV:0≤V)(hCarry:∀ q:CC C,|carry X.eval q|≤V)
    (hSmall:∀ q∈Ac\Aff,∀ i:Fin 2,∀ a:Fin 3,
      |(X.eval.Mᵀ *ᵥ eAll X.eval) (q,i,a)-X.eval.coarse (q,i,a)|≤E)
    (hDef:∀ q∈Ac\Aff,∀ i:Fin 2,∀ a:Fin 3,∑ p:CC C,|defectMatrix X.eval (q,i,a) p|≤Bdef)
    (hNoLarge:∀ q∈Ac\Aff,chord (X.coarseGroup q)≤δc)
    (hCf:0≤Cf)(hCn:0≤Cn)(hCa:0≤Ca)(hFine:Cf≤X.bf/16)(hNoise:Cn/(2*W)≤X.κ/16)
    (hLargeFine:Ca*X.t≤(X.bf/16)*T)(hLargeNoise:Ca*X.t^2≤(X.κ/16)*T^2)
    (hNumericalAffected:(∑ q∈Aff,(coarseLoss X δc q+|mismatchEnergy X.eval q|+|defectEnergy X.eval q|))≤
      Cf*fineLinear X Af+Cn*X.t*(∑ b∈veryNoise X Ab (2*W*X.t),chord (X.noiseGroup b))+
      Ca*X.t^2*((veryFine X Af T).card:ℝ)+Ca*X.t^2*((veryNoise X Ab T).card:ℝ))
    (hDelayedUnaffected:(X.cdc*X.tc^4/8+6*V*E+3*V^2*Bdef)*((Ac\Aff).card:ℝ)≤
      c/4*X.t^2*(actualN X Af Ab G δf W:ℝ))
    -- Literal direct (10.5) Box geometry and native column prices on the
    -- SAME physical owner, now retaining the sum of all flagged faces.
    (box:C→Finset F)(bd:C→Finset B)(k μ Lfr Lfc Lnr Lnc:ℝ)
    (hk:0≤k)(hμ:0≤μ)(hLfr:0≤Lfr)(hLfc:0≤Lfc)(hLnr:0≤Lnr)(hLnc:0≤Lnc)
    (hBox:∀ z:C×Fin 3,chord (X.coarseGroup z.1)≤fineBoxValue X box k z+noiseBoxValue X bd z)
    (hFr:∀ z:C×Fin 3,∑ p:F,|fineBoxCoef box k p z|≤Lfr)
    (hFc:∀ p∈Af,X.t<chord (X.fineGroup p)→∑ z:C×Fin 3,|fineBoxCoef box k p z|≤Lfc)
    (hNr:∀ z:C×Fin 3,∑ b:B,|noiseBoxCoef bd b z|≤Lnr)
    (hNc:∀ b∈Ab,2*W*X.t<chord (X.noiseGroup b)→∑ z:C×Fin 3,|noiseBoxCoef bd b z|≤Lnc)
    (hOwnF:∀ q∈Ac,∀ p∈box q,X.t<chord (X.fineGroup p)→p∈Af)
    (hOwnB:∀ q∈Ac,∀ b∈bd q,2*W*X.t<chord (X.noiseGroup b)→b∈Ab)
    (hBoxSmall:X.t*Lfr+(2*W*X.t)*Lnr≤δc/2)
    (hMedium:μ*X.t≤X.cdc*X.tc/4)(hFineMag:μ*(2*Lfc)≤X.bf/4)
    (hNoiseMag:μ*(Lnc/W)≤X.κ/4):
    c/8*X.t^2*(actualN X Af Ab G δf W:ℝ)+μ/8*X.t*flaggedMagnitude X Ac≤rawOwner X Af Ab Ac Ak:=by
  have hRaw:=nativeRawOwner X Af Ab Ac Ak δf W δc Lcap Bfine Bnoise Cpath hcd hκ hcdc ht hs hTc hfit
    hL hBf hBn hC hδc hbc hell hMf hMn hpreQuad hpreLinear hpreOmit hpreNoise hrow hcol hface hd hOwner hClosure
  have hfCount:=actualFlagSharedCount X Af Ab Ac G δf W δc T Kinc med fine noise htT hWT hCover hMed hFineFlag hNoiseFlag
  have hShare: (actualN X Af Ab G δf W:ℝ)≤(Kinc+1:ℝ)*(rootCount X Af Ab Ac δf W δc:ℝ):=by
    exact_mod_cast actualTotalSeedShare X Af Ab Ac G δf W δc Kinc hfCount
  have hPos:=actualPositiveOwnerCount X Af Ab Ac δf W δc c (Kinc+1:ℝ) (actualN X Af Ab G δf W)
    hcd hbf hκ hcdc ht.le hTc hδf hW.le hc hShare hCountW hCountF hCountB hCountC
  let LA:=∑ q∈Aff,(coarseLoss X δc q+|mismatchEnergy X.eval q|+|defectEnergy X.eval q|)
  let LU:=(X.cdc*X.tc^4/8+6*V*E+3*V^2*Bdef)*((Ac\Aff).card:ℝ)
  have ha:=affectedPriceAbsorb X Af Ab W T Cf Cn Ca LA ht.le hW hT htT hWT hCf hCn hCa hbf hκ
    hFine hNoise hLargeFine hLargeNoise hNumericalAffected
  have hLoss:lossOwner X Ac δc≤LA+LU:=actualOwnerLossPartition X Ac Aff δc V E Bdef LA
    hAff hcdc hTc hV hCarry hSmall hDef hNoLarge (le_refl _)
  have hJoint:=actualOwnerJointLossAbsorb X Af Ab Ac δf W δc c LA LU (actualN X Af Ab G δf W)
    hcd hcdc hTc ha hDelayedUnaffected hLoss
  have hLarge:=actualThirdMagnitudePrice X Af Ab Ac box bd k W δc Lfr Lfc Lnr Lnc
    hk hW ht.le hLfr hLfc hLnr hLnc hBox hFr hFc hNr hNc hOwnF hOwnB hBoxSmall
  have hMag:=actualPositiveOwnerMagnitude X Af Ab Ac δf W δc μ Lfc Lnc hμ ht.le hW hbf hκ hLfc hLnc
    hMedium hFineMag hNoiseMag hLarge
  exact actualRawOwnerSeedAndMagnitude X Af Ab Ac Ak δf W δc c μ (actualN X Af Ab G δf W)
    hRaw hPos hMag hJoint

end
end XuGap.ActualLocalOwnerClosureRawMagnitude851
#print axioms XuGap.ActualLocalOwnerClosureRawMagnitude851.actualLocalOwnerRawMagnitude
