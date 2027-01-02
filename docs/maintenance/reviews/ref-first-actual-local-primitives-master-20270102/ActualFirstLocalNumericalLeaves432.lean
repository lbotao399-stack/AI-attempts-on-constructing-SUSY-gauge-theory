import ActualFirstIndependentBoxFields432
import OriginalActualAffectedNativeFineSource851
import OriginalActualAffectedNativeNoiseBound851

/-! Exact remaining mathematical analytic/schedule value leaves,
NOT a final local reserve, affected sum, selector/flag closure or
unaffected delayed total. These are the inputs to the actual
first canonical local master. Source candidate. -/
namespace XuGap.ActualFirstLocalPrimitiveOwner432
open scoped BigOperators Matrix
open ActualPhysicalRowPriceBinding851 ActualSixPhysicalRows851
 ActualNativeReserveFromCarry851 ActualNativeOwnerFineCount851
 ActualCompleteFineReserve851 ActualOwnerMismatchDefectPrice851
 ActualOwnerLossPartition851 ActualAffectedNativeFineSource851 ActualAffectedNativeNoiseBound851
noncomputable section
variable {F B C K : Type}[Fintype F][Fintype B][Fintype C][Fintype K]
 [DecidableEq F][DecidableEq B][DecidableEq C]{n m:ℕ}[NeZero n][NeZero m]
variable (X:Input (n:=n)(m:=m)(F:=F)(B:=B)(C:=C)(K:=K))
variable (Af:Finset F)(Ab:Finset B)(Ac Aff:Finset C)
variable (δf W δc T c μ:ℝ)(Daff Rinner Kinc:ℕ)
variable (box:IndependentActualBoxFields X Af Ab Ac W δc μ)

/-- These are the row cap/schedule and actual local weak Taylor
leaves derived from the mathematical source. No final aggregate. -/
structure ActualFirstLocalNumericalLeaves where
  Lcap : ℝ
  Bfine : ℝ
  Bnoise : ℝ
  Cpath : ℝ
  BrowF : ℝ
  BrowN : ℝ
  Lcrow : ℝ
  Lccol : ℝ
  E : ℝ
  BdefSmall : ℝ
  BdefAbs : ℝ
  hcd : 0≤X.cd
  hκ : 0≤X.κ
  hcdc : 0≤X.cdc
  hbf : 0≤X.bf
  ht : 0<X.t
  hs : 0<X.rsel
  hTc : 0≤X.tc
  hfit : X.tc≤2*X.t
  htcSmall : X.tc≤1
  hbc0 : 0≤X.bc
  hL : 0≤Lcap
  hBf : 0≤Bfine
  hBn : 0≤Bnoise
  hC : 0≤Cpath
  hBrF : 0≤BrowF
  hBrN : 0≤BrowN
  hLcr : 0≤Lcrow
  hLcc : 0≤Lccol
  hE : 0≤E
  hDefSmall : 0≤BdefSmall
  hDefAbs : 0≤BdefAbs
  hδc : δc≤1
  hbc : X.bc≤X.cdc/8
  hδf : 0<δf
  hδstrict : 2*δf<1
  hW : 0<W
  hc : 0≤c
  hell : ∀ p:C,∀ a:Fin 3,∑ q:C×Fin 3,|X.ellc (p,a) q|*Real.exp (X.dc p q.1/X.rsel)≤Lcap
  hMf : ∀ p:F,∀ i:Fin 2,∀ a:Fin 3,∑ q:CC C,|X.M (.inl (p,i,a)) q|≤Bfine
  hMn : ∀ b:B,∀ a:Fin 3,∑ q:CC C,|X.M (.inr (b,a)) q|≤Bnoise
  hMfrow : ∀ q:CC C,∑ p:FC F,|X.M (.inl p) q|≤BrowF
  hMnrow : ∀ q:CC C,∑ p:BC B,|X.M (.inr p) q|≤BrowN
  hpreQuad : 24*Bfine*carryCap X Lcap≤Real.sqrt X.cd*δf
  hpreLinear : 12*Bfine*carryCap X Lcap*Real.sqrt X.cd≤X.bf
  hpreOmit : 24*Bfine*carryCap X Lcap*Cpath*(nativeCountCap X+1)≤X.bf
  hpreNoise : 24*Bnoise*carryCap X Lcap≤Real.sqrt X.κ*W
  hrow : ∀ p:F,∀ a:Fin 3,∑ q:F×Fin 3,|X.ell (p,a) q|≤Cpath
  hcol : ∀ q:F×Fin 3,∑ p:F×Fin 3,|X.ell p q|≤Cpath
  hellcRow : ∀ q:C,∀ a:Fin 3,∑ z:C×Fin 3,|X.ellc (q,a) z|≤Lcrow
  hellcCol : ∀ z:C×Fin 3,∑ p:C×Fin 3,|X.ellc p z|≤Lccol
  hT : 0<T
  htT : X.t≤T
  hTnoise : 2*W*X.t≤T
  hSmallBox : T*(box.Lfr+box.Lnr)≤δc
  hCountW : c*(Kinc+1:ℝ)≤X.cd*δf^2/4
  hCountF : c*(Kinc+1:ℝ)≤X.bf/4
  hCountB : c*(Kinc+1:ℝ)≤X.κ*W^2/4
  hCountC : c*(Kinc+1:ℝ)*X.t^2≤X.cdc/4*X.tc^2
  hSmall : ∀q∈Ac\Aff,∀i:Fin 2,∀a:Fin 3,
    |(X.eval.Mᵀ *ᵥ eAll X.eval) (q,i,a)-X.eval.coarse (q,i,a)|≤E
  hDef : ∀q∈Ac\Aff,∀i:Fin 2,∀a:Fin 3,∑ p:CC C,|defectMatrix X.eval (q,i,a) p|≤BdefSmall
  hDefFull : ∀q:C,∀i:Fin 2,∀a:Fin 3,∑ p:CC C,|defectMatrix X.eval (q,i,a) p|≤BdefAbs
  hFine : (2*carryCap X Lcap)*(3*Bfine*(Real.sqrt X.cd+Cpath)+
      (Real.sqrt X.cdc+Lccol)*box.Lfc)+2*X.bc*box.Lfc≤X.bf/16
  hNoise : ((2*carryCap X Lcap)*(3*Bnoise*Real.sqrt X.κ+
      (Real.sqrt X.cdc+Lccol)*box.Lnc)+2*X.bc*box.Lnc)/(2*W)≤X.κ/16
  hDelay : 24*(2*(Rinner:ℝ)+1)^4*
    (X.cdc*X.tc^4/8+6*(2*carryCap X Lcap*X.t)*E+
      3*(2*carryCap X Lcap*X.t)^2*BdefSmall)≤c/4*X.t^2
  -- Exact affected Ca from original source arithmetic, not affected sum.
  hLargeFine :
    ((X.cdc+3*(2*carryCap X Lcap)^2*BdefAbs+
      (2*carryCap X Lcap)*(6*BrowF*max (Real.sqrt X.cd) Cpath+
        12*W*BrowN*Real.sqrt X.κ+6*max (Real.sqrt X.cdc) Lcrow*(box.Lfr+2*W*box.Lnr))+
      2*X.bc*(box.Lfr+2*W*box.Lnr))*(6*(2*(Daff:ℝ)+1)^4))*X.t≤(X.bf/16)*T
  hLargeNoise :
    ((X.cdc+3*(2*carryCap X Lcap)^2*BdefAbs+
      (2*carryCap X Lcap)*(6*BrowF*max (Real.sqrt X.cd) Cpath+
        12*W*BrowN*Real.sqrt X.κ+6*max (Real.sqrt X.cdc) Lcrow*(box.Lfr+2*W*box.Lnr))+
      2*X.bc*(box.Lfr+2*W*box.Lnr))*(6*(2*(Daff:ℝ)+1)^4))*X.t^2≤(X.κ/16)*T^2

end
end XuGap.ActualFirstLocalPrimitiveOwner432
