import ActualOldAffectedLocalCoarsePrices432
import ActualOldRegisteredSignedAffectedClosure432

/-! Actual registered four affected price terms for original (10.14).
Exact source constants from the prior corrected T/ell numerical row
and column caps and true physical Box; no aggregate hNumericalAffected
premise. Source-only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualPhysicalRowPriceBinding851
  XuGap.ActualNativeCurvatureChord851 XuGap.ActualSixPhysicalRows851
  XuGap.ActualAffectedCoarseBoxPrice851 XuGap.ActualAffectedNativeCoarseSource851
  XuGap.ActualAffectedNativeFineSource851 XuGap.ActualAffectedNativeFineBound851
  XuGap.ActualAffectedNativeNoiseBound851 XuGap.ActualAffectedLossFromRows851
  XuGap.ActualCompleteFineReserve851 XuGap.ActualVeryLargeSeedPrice851
noncomputable section
open scoped BigOperators
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local notation "F" => RegisteredFace N.val
local notation "B" => RegisteredBond M.val
local notation "C" => RegisteredFace M.val
local notation "I" => Input (n:=N.val)(m:=M.val)(F:=F)(B:=B)(C:=C)(K:=RegisteredComplement M.val)
variable (X:I)(Af:Finset F)(Ab:Finset B)(Aff:Finset C)
variable (hFine:∀p,X.fx p=p.1)
variable (hCoarse:∀q,X.cx q=q.1∧X.cμ q=orderedFaceAxis q.2 0∧X.cν q=orderedFaceAxis q.2 1)
variable (hBond:∀b,X.bond b=b)
variable (L R:ℕ)(hL:0<L)(hNM:N.val=L*M.val)(k W:ℝ)(hk:0≤k)(hW:0≤W)(ht:0≤X.t)
local notation "box" => actualOldRegisteredFineBox432 L R
local notation "bd" => actualOldCoarseBoundarySet432
local notation "Rf" => k*(6*(L:ℝ)^4*(2*(R:ℝ)+1)^4)
local notation "Cf" => 3*k*(256*(1+(R:ℝ))^4)
local notation "Cn" => 3*(256*(1+(1:ℝ))^4)
local notation "SF" => ∑ p∈S X∩Af,chord (X.fineGroup p)
local notation "SN" => ∑ b∈veryNoise X Ab (2*W*X.t),chord (X.noiseGroup b)
variable (Mfrow Mfcol Mnrow Mncol Efrow Efcol Ecrow Eccol:ℝ)
variable (hMfrow:0≤Mfrow)(hMfcol:0≤Mfcol)(hMnrow:0≤Mnrow)(hMncol:0≤Mncol)
variable (hEfrow:0≤Efrow)(hEfcol:0≤Efcol)(hEcrow:0≤Ecrow)(hEccol:0≤Eccol)
variable (hMFr:∀q∈affectedSlots Aff,∑p:FC F,|X.M (.inl p) q|≤Mfrow)
variable (hMFc:∀p:FC F,∑q:CC C,|X.M (.inl p) q|≤Mfcol)
variable (hMNr:∀q∈affectedSlots Aff,∑p:BC B,|X.M (.inr p) q|≤Mnrow)
variable (hMNc:∀p:BC B,∑q:CC C,|X.M (.inr p) q|≤Mncol)
variable (hEFr:∀p:F,∀a:Fin 3,∑z:F×Fin 3,|X.ell (p,a) z|≤Efrow)
variable (hEFc:∀z:F×Fin 3,∑p:F×Fin 3,|X.ell p z|≤Efcol)
variable (hECr:∀p:C,∀a:Fin 3,∑z:C×Fin 3,|X.ellc (p,a) z|≤Ecrow)
variable (hECc:∀z:C×Fin 3,∑p:C×Fin 3,|X.ellc p z|≤Eccol)
variable (hPathF:∀ q∈affectedSlots Aff,∀ z:F×Fin 3,z.1∉Af→X.t<chord (X.fineGroup z.1)→
      ∀ p:FC F,X.M (.inl p) q=0 ∨ fineCoef X z p=0)
variable (hPathN:∀ q∈affectedSlots Aff,∀ z:BC B,z.1∉Ab→2*W*X.t<chord (X.noiseGroup z.1)→
      X.M (.inr z) q=0)
variable (hBoxC:∀q∈affectedSlots Aff,∀z:C×Fin 3,coarseCoef X z q≠0→
      chord (X.coarseGroup z.1)≤fineBoxValue X box k z+noiseBoxValue X bd z)
variable (hCPathF:∀q∈affectedSlots Aff,∀p:F,p∉Af→X.t<chord (X.fineGroup p)→∀z:C×Fin 3,
      coarseCoef X z q=0 ∨ fineBoxCoef box k p z=0)
variable (hCPathN:∀q∈affectedSlots Aff,∀b:B,b∉Ab→2*W*X.t<chord (X.noiseGroup b)→∀z:C×Fin 3,
      coarseCoef X z q=0 ∨ noiseBoxCoef bd b z=0)
variable (hBoxD:∀q∈Aff,∀z:C×Fin 3,z.1=q→
      chord (X.coarseGroup z.1)≤fineBoxValue X box k z+noiseBoxValue X bd z)
variable (hOwnF:∀q∈Aff,∀p∈box q,X.t<chord (X.fineGroup p)→p∈Af)
variable (hOwnB:∀q∈Aff,∀b∈bd q,2*W*X.t<chord (X.noiseGroup b)→b∈Ab)

/-- Exact four original loss prices: Bf,Bn,Bc,Bbox bounded
fixed-stage per affected anchor, fine linear column coefficients
Ff,Fc,Fbox all before-L O(L^-2), noise Nn,Nc,Nbox bounded. -/
theorem actualOldAffectedFourSourcePrice432:
    (MfTerm X Aff≤(6*Mfrow*max (Real.sqrt X.cd) Efrow)*X.t*(Aff.card:ℝ)+
      (3*Mfcol*(Real.sqrt X.cd+Efcol))*SF+0*SN) ∧
    (MnTerm X Aff≤(12*W*Mnrow*Real.sqrt X.κ)*X.t*(Aff.card:ℝ)+
      0*SF+(3*Mncol*Real.sqrt X.κ)*SN) ∧
    (coarseAbsTerm X Aff≤(6*max (Real.sqrt X.cdc) Ecrow*(Rf+8*W))*X.t*(Aff.card:ℝ)+
      ((Real.sqrt X.cdc+Eccol)*Cf)*SF+((Real.sqrt X.cdc+Eccol)*Cn)*SN) ∧
    (coarseChordTerm X Aff≤(Rf+8*W)*X.t*(Aff.card:ℝ)+Cf*SF+Cn*SN):=by
  have hf:=actualAffectedMfPrice X Af Aff Mfrow Mfcol Efrow Efcol ht hMfrow hMfcol hEfrow hEfcol
    hMFr hMFc hEFr hEFc hPathF
  have hn:=actualAffectedMnPrice X Ab Aff W Mnrow Mncol hW ht hMnrow hMncol hMNr hMNc hPathN
  have hc:=actualOldAffectedCoarseAbsPrice432 X Af Ab Aff hFine hCoarse hBond L R hL hNM k W hk hW ht
    Ecrow Eccol hEcrow hEccol hECr hECc hBoxC hCPathF hCPathN
  have hd:=actualOldAffectedCoarseChordPrice432 X Af Ab Aff hFine hCoarse hBond L R hL hNM k W hk hW ht
    hBoxD hOwnF hOwnB
  unfold MfTerm MnTerm
  refine ⟨?_,?_,?_,?_⟩ <;> nlinarith

end
end Step17Source.Occupied.Marked
