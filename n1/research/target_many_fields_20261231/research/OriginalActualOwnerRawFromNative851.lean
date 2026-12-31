import OriginalActualNativeOwnerRawReserve851
import OriginalActualOwnerFineFromCarry851

/-! Literal native positive reserve of all six original (10.9) rows on
one actual owner. Fine and noise point energy assumptions are removed:
actual physical input, directed retained selector witnesses and true
pre-L path/carry bounds supply them. Negative joint mismatch/defect
and coarse terms remain explicit in lossOwner; no (12.9) claim. -/
namespace XuGap.ActualOwnerRawFromNative851
open ActualPhysicalRowPriceBinding851 ActualNativeCurvatureChord851
 ActualSixPhysicalRows851 ActualCompleteFineReserve851
 ActualNativeReserveFromCarry851 ActualNativeOwnerFineCount851 ActualOwnerFineFromCarry851
 ActualNativeOwnerRawReserve851 ActualNativeNoiseReserve851
 ActualFailedSelectorWitnessPrice851 ActualNativeFaceSelectorBall851
open scoped BigOperators Matrix
noncomputable section
variable {F B C K:Type} [Fintype F] [Fintype B] [Fintype C] [Fintype K]
 [DecidableEq F] [DecidableEq C] {n m:ℕ} [NeZero n] [NeZero m]
variable (X:Input (n:=n) (m:=m) (F:=F) (B:=B) (C:=C) (K:=K))

theorem nativeRawOwner (Af:Finset F)(Ab:Finset B)(Ac:Finset C)(Ak:Finset K)
    (δf δb δc Lcap Bfine Bnoise Cpath:ℝ)
    (hcd:0≤X.cd)(hκ:0≤X.κ)(hcdc:0≤X.cdc)(ht:0<X.t)(hs:0<X.rsel)(hTc:0≤X.tc)(hfit:X.tc≤2*X.t)
    (hL:0≤Lcap)(hBf:0≤Bfine)(hBn:0≤Bnoise)(hC:0≤Cpath)(hδc:δc≤1)(hbc:X.bc≤X.cdc/8)
    (hell:∀ p:C,∀ a:Fin 3,∑ q:C×Fin 3,|X.ellc (p,a) q| * Real.exp (X.dc p q.1/X.rsel)≤Lcap)
    (hMf:∀ p:F,∀ i:Fin 2,∀ a:Fin 3,∑ q:CC C,|X.M (.inl (p,i,a)) q|≤Bfine)
    (hMn:∀ b:B,∀ a:Fin 3,∑ q:CC C,|X.M (.inr (b,a)) q|≤Bnoise)
    (hpreQuad:24*Bfine*carryCap X Lcap≤Real.sqrt X.cd*δf)
    (hpreLinear:12*Bfine*carryCap X Lcap*Real.sqrt X.cd≤X.bf)
    (hpreOmit:24*Bfine*carryCap X Lcap*Cpath*(nativeCountCap X+1)≤X.bf)
    (hpreNoise:24*Bnoise*carryCap X Lcap≤Real.sqrt X.κ*δb)
    (hrow:∀ p:F,∀ a:Fin 3,∑ q:F×Fin 3,|X.ell (p,a) q|≤Cpath)
    (hcol:∀ q:F×Fin 3,∑ p:F×Fin 3,|X.ell p q|≤Cpath)
    (hface:Function.Injective (fun p:F=>(X.fx p,X.fμ p,X.fν p)))
    (hd:∀ p q:F,X.df p q=faceDist (fineAnchor X) p q)
    (hOwner:∀ p∈D X,p∈Af→∃ q∈S X,q∈Af ∧ p∈ball X.df q (X.rsel*Real.log (chord (X.fineGroup q)/X.t)))
    (hClosure:∀ p∈D X∩Af,∀ a:Fin 3,∀ q:F×Fin 3,
      q.1∉Af→X.t<chord (X.fineGroup q.1)→X.ell (p,a) q=0):
    positiveOwner X Af Ab Ac δf δb δc-lossOwner X Ac δc≤rawOwner X Af Ab Ac Ak:=by
  have hf:=actualOwnerFineFromCarry X Af δf Lcap Bfine Cpath hcd hL hBf ht hs hTc hfit hC hell hMf
    hpreQuad hpreLinear hpreOmit hrow hcol hface hd hOwner hClosure
  have hn:∀ b∈Ab,noiseReserve X δb b≤noiseEnergy X.eval b:=by
    intro b _
    exact actualNoiseReserve X δb Lcap Bnoise hκ hL hBn ht.le hTc hfit hell hMn hpreNoise b
  exact actualRawOwnerPrice X Af Ab Ac Ak δf δb δc hcdc hTc hδc hbc hf hn

end
end XuGap.ActualOwnerRawFromNative851
#print axioms XuGap.ActualOwnerRawFromNative851.nativeRawOwner
