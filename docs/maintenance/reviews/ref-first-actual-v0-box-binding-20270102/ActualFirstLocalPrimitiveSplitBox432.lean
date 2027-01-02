import ActualFirstLocalPrimitiveOwner432
/-! Native source candidate. Split the exact previous record; not a
supplied hInner/hAnn/hReserve. The exact physical six-row expressions
and local all-array Box inputs remain the genuine premises. -/
namespace XuGap.ActualFirstLocalPrimitiveOwner432
open XuGap.ActualLocalOwnerClosureRawMagnitude851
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


structure BeforeActualBoxPrimitives (Af:Finset F)(Ab:Finset B)(Ac:Finset C)(Ak:Finset K)
    (G:Finset Flag)(c μ:ℝ) where
  Aff : Finset C
  δf : ℝ
  W : ℝ
  δc : ℝ
  Lcap : ℝ
  Bfine : ℝ
  Bnoise : ℝ
  Cpath : ℝ
  T : ℝ
  Cf : ℝ
  Cn : ℝ
  Ca : ℝ
  V : ℝ
  E : ℝ
  Bdef : ℝ
  Kinc : ℕ
  med : C→Finset Flag
  fine : F→Finset Flag
  noise : B→Finset Flag
  hcd : 0≤X.cd
  hκ : 0≤X.κ
  hcdc : 0≤X.cdc
  hbf : 0≤X.bf
  ht : 0<X.t
  hs : 0<X.rsel
  hTc : 0≤X.tc
  hfit : X.tc≤2*X.t
  hL : 0≤Lcap
  hBf : 0≤Bfine
  hBn : 0≤Bnoise
  hC : 0≤Cpath
  hδc : δc≤1
  hbc : X.bc≤X.cdc/8
  hδf : 0≤δf
  hW : 0<W
  hc : 0≤c
  hell : ∀ p:C,∀ a:Fin 3,∑ q:C×Fin 3,|X.ellc (p,a) q| * Real.exp (X.dc p q.1/X.rsel)≤Lcap
  hMf : ∀ p:F,∀ i:Fin 2,∀ a:Fin 3,∑ q:CC C,|X.M (.inl (p,i,a)) q|≤Bfine
  hMn : ∀ b:B,∀ a:Fin 3,∑ q:CC C,|X.M (.inr (b,a)) q|≤Bnoise
  hpreQuad : 24*Bfine*carryCap X Lcap≤Real.sqrt X.cd*δf
  hpreLinear : 12*Bfine*carryCap X Lcap*Real.sqrt X.cd≤X.bf
  hpreOmit : 24*Bfine*carryCap X Lcap*Cpath*(nativeCountCap X+1)≤X.bf
  hpreNoise : 24*Bnoise*carryCap X Lcap≤Real.sqrt X.κ*W
  hrow : ∀ p:F,∀ a:Fin 3,∑ q:F×Fin 3,|X.ell (p,a) q|≤Cpath
  hcol : ∀ q:F×Fin 3,∑ p:F×Fin 3,|X.ell p q|≤Cpath
  hface : Function.Injective (fun p:F=>(X.fx p,X.fμ p,X.fν p))
  hd : ∀ p q:F,X.df p q=faceDist (fineAnchor X) p q
  hOwner : ∀ p∈D X,p∈Af→∃ q∈S X,q∈Af ∧ p∈ball X.df q (X.rsel*Real.log (chord (X.fineGroup q)/X.t))
  hClosure : ∀ p∈D X∩Af,∀ a:Fin 3,∀ q:F×Fin 3,
      q.1∉Af→X.t<chord (X.fineGroup q.1)→X.ell (p,a) q=0
  hT : 0<T
  htT : X.t≤T
  hWT : W*X.t≤T
  hCover : G⊆((mediumSet X Ac δc).biUnion med)∪((veryFine X Af T).biUnion fine)∪((veryNoise X Ab T).biUnion noise)
  hMed : ∀ q∈mediumSet X Ac δc,(med q).card≤Kinc
  hFineFlag : ∀ p∈veryFine X Af T,(fine p).card≤Kinc
  hNoiseFlag : ∀ b∈veryNoise X Ab T,(noise b).card≤Kinc
  hCountW : c*(Kinc+1:ℝ)≤X.cd*δf^2/4
  hCountF : c*(Kinc+1:ℝ)≤X.bf/4
  hCountB : c*(Kinc+1:ℝ)≤X.κ*W^2/4
  hCountC : c*(Kinc+1:ℝ)*X.t^2≤X.cdc/4*X.tc^2
  hAff : Aff⊆Ac
  hV : 0≤V
  hCarry : ∀ q:CC C,|carry X.eval q|≤V
  hSmall : ∀ q∈Ac\Aff,∀ i:Fin 2,∀ a:Fin 3,
      |(X.eval.Mᵀ *ᵥ eAll X.eval) (q,i,a)-X.eval.coarse (q,i,a)|≤E
  hDef : ∀ q∈Ac\Aff,∀ i:Fin 2,∀ a:Fin 3,∑ p:CC C,|defectMatrix X.eval (q,i,a) p|≤Bdef
  hNoLarge : ∀ q∈Ac\Aff,chord (X.coarseGroup q)≤δc
  hCf : 0≤Cf
  hCn : 0≤Cn
  hCa : 0≤Ca
  hFine : Cf≤X.bf/16
  hNoise : Cn/(2*W)≤X.κ/16
  hLargeFine : Ca*X.t≤(X.bf/16)*T
  hLargeNoise : Ca*X.t^2≤(X.κ/16)*T^2
  hNumericalAffected : (∑ q∈Aff,(coarseLoss X δc q+|mismatchEnergy X.eval q|+|defectEnergy X.eval q|))≤
      Cf*fineLinear X Af+Cn*X.t*(∑ b∈veryNoise X Ab (2*W*X.t),chord (X.noiseGroup b))+
      Ca*X.t^2*((veryFine X Af T).card:ℝ)+Ca*X.t^2*((veryNoise X Ab T).card:ℝ)
  hDelayedUnaffected : (X.cdc*X.tc^4/8+6*V*E+3*V^2*Bdef)*((Ac\Aff).card:ℝ)≤
      c/4*X.t^2*(actualN X Af Ab G δf W:ℝ)

structure ActualBoxFields (Af:Finset F)(Ab:Finset B)(Ac:Finset C)(Ak:Finset K)
    (G:Finset Flag)(c μ:ℝ)(p:BeforeActualBoxPrimitives X Af Ab Ac Ak G c μ) where
  box : C→Finset F
  bd : C→Finset B
  k : ℝ
  Lfr : ℝ
  Lfc : ℝ
  Lnr : ℝ
  Lnc : ℝ
  hk : 0≤k
  hμ : 0≤μ
  hLfr : 0≤Lfr
  hLfc : 0≤Lfc
  hLnr : 0≤Lnr
  hLnc : 0≤Lnc
  hBox : ∀ z:C×Fin 3,z.1∈Ac→chord (X.coarseGroup z.1)≤fineBoxValue X box k z+noiseBoxValue X bd z
  hFr : ∀ z:C×Fin 3,∑ p:F,|fineBoxCoef box k p z|≤Lfr
  hFc : ∀ p∈Af,X.t<chord (X.fineGroup p)→∑ z:C×Fin 3,|fineBoxCoef box k p z|≤Lfc
  hNr : ∀ z:C×Fin 3,∑ b:B,|noiseBoxCoef bd b z|≤Lnr
  hNc : ∀ b∈Ab,2*p.W*X.t<chord (X.noiseGroup b)→∑ z:C×Fin 3,|noiseBoxCoef bd b z|≤Lnc
  hOwnF : ∀ q∈Ac,∀ p∈box q,X.t<chord (X.fineGroup p)→p∈Af
  hOwnB : ∀ q∈Ac,∀ b∈bd q,2*p.W*X.t<chord (X.noiseGroup b)→b∈Ab
  hBoxSmall : X.t*Lfr+(2*p.W*X.t)*Lnr≤p.δc/2
  hMedium : μ*X.t≤X.cdc*X.tc/4
  hFineMag : μ*(2*Lfc)≤X.bf/4
  hNoiseMag : μ*(Lnc/p.W)≤X.κ/4


def completeActualPrimitiveFromBox432
    (Af:Finset F)(Ab:Finset B)(Ac:Finset C)(Ak:Finset K)(G:Finset Flag)(c μ:ℝ)
    (p:BeforeActualBoxPrimitives X Af Ab Ac Ak G c μ)
    (b:ActualBoxFields X Af Ab Ac Ak G c μ p):LocalPrimitives X Af Ab Ac Ak G c μ where
  Aff:=p.Aff
  δf:=p.δf
  W:=p.W
  δc:=p.δc
  Lcap:=p.Lcap
  Bfine:=p.Bfine
  Bnoise:=p.Bnoise
  Cpath:=p.Cpath
  T:=p.T
  Cf:=p.Cf
  Cn:=p.Cn
  Ca:=p.Ca
  V:=p.V
  E:=p.E
  Bdef:=p.Bdef
  Kinc:=p.Kinc
  med:=p.med
  fine:=p.fine
  noise:=p.noise
  hcd:=p.hcd
  hκ:=p.hκ
  hcdc:=p.hcdc
  hbf:=p.hbf
  ht:=p.ht
  hs:=p.hs
  hTc:=p.hTc
  hfit:=p.hfit
  hL:=p.hL
  hBf:=p.hBf
  hBn:=p.hBn
  hC:=p.hC
  hδc:=p.hδc
  hbc:=p.hbc
  hδf:=p.hδf
  hW:=p.hW
  hc:=p.hc
  hell:=p.hell
  hMf:=p.hMf
  hMn:=p.hMn
  hpreQuad:=p.hpreQuad
  hpreLinear:=p.hpreLinear
  hpreOmit:=p.hpreOmit
  hpreNoise:=p.hpreNoise
  hrow:=p.hrow
  hcol:=p.hcol
  hface:=p.hface
  hd:=p.hd
  hOwner:=p.hOwner
  hClosure:=p.hClosure
  hT:=p.hT
  htT:=p.htT
  hWT:=p.hWT
  hCover:=p.hCover
  hMed:=p.hMed
  hFineFlag:=p.hFineFlag
  hNoiseFlag:=p.hNoiseFlag
  hCountW:=p.hCountW
  hCountF:=p.hCountF
  hCountB:=p.hCountB
  hCountC:=p.hCountC
  hAff:=p.hAff
  hV:=p.hV
  hCarry:=p.hCarry
  hSmall:=p.hSmall
  hDef:=p.hDef
  hNoLarge:=p.hNoLarge
  hCf:=p.hCf
  hCn:=p.hCn
  hCa:=p.hCa
  hFine:=p.hFine
  hNoise:=p.hNoise
  hLargeFine:=p.hLargeFine
  hLargeNoise:=p.hLargeNoise
  hNumericalAffected:=p.hNumericalAffected
  hDelayedUnaffected:=p.hDelayedUnaffected
  box:=b.box
  bd:=b.bd
  k:=b.k
  Lfr:=b.Lfr
  Lfc:=b.Lfc
  Lnr:=b.Lnr
  Lnc:=b.Lnc
  hk:=b.hk
  hμ:=b.hμ
  hLfr:=b.hLfr
  hLfc:=b.hLfc
  hLnr:=b.hLnr
  hLnc:=b.hLnc
  hBox:=b.hBox
  hFr:=b.hFr
  hFc:=b.hFc
  hNr:=b.hNr
  hNc:=b.hNc
  hOwnF:=b.hOwnF
  hOwnB:=b.hOwnB
  hBoxSmall:=b.hBoxSmall
  hMedium:=b.hMedium
  hFineMag:=b.hFineMag
  hNoiseMag:=b.hNoiseMag

end
end XuGap.ActualFirstLocalPrimitiveOwner432
