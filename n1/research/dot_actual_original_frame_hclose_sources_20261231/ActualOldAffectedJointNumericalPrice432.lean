import ActualOldAffectedFourSourcePrice432

/-! Actual original joint affected loss using explicit four source constants and actual local carry/defect, no aggregate hNumericalAffected. Source-only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualPhysicalRowPriceBinding851
  XuGap.ActualNativeCurvatureChord851 XuGap.ActualSixPhysicalRows851
  XuGap.ActualAffectedCoarseBoxPrice851 XuGap.ActualAffectedNativeCoarseSource851
  XuGap.ActualAffectedNativeFineSource851 XuGap.ActualAffectedNativeFineBound851
  XuGap.ActualAffectedNativeNoiseBound851 XuGap.ActualAffectedLossFromRows851
  XuGap.ActualCompleteFineReserve851 XuGap.ActualVeryLargeSeedPrice851
  XuGap.ActualOwnerLossPartition851 XuGap.ActualOwnerMismatchDefectPrice851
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


local notation "Bf" => 6*Mfrow*max (Real.sqrt X.cd) Efrow
local notation "Bn" => 12*W*Mnrow*Real.sqrt X.κ
local notation "Bc" => 6*max (Real.sqrt X.cdc) Ecrow*(Rf+8*W)
local notation "Bbox" => Rf+8*W
local notation "Ff" => 3*Mfcol*(Real.sqrt X.cd+Efcol)
local notation "Fc" => (Real.sqrt X.cdc+Eccol)*Cf
local notation "Nn" => 3*Mncol*Real.sqrt X.κ
local notation "Nc" => (Real.sqrt X.cdc+Eccol)*Cn

theorem actualOldAffectedJointNumericalPrice432
    (δ T Ccarry Bdef CountCap:ℝ)
    (hTc:0≤X.tc)(hTcFit:X.tc≤2*X.t)(hsmall:X.tc≤(Real.sqrt 2))
    (hcd:0≤X.cdc)(hbc:0≤X.bc)(hCcarry:0≤Ccarry)(hBdef:0≤Bdef)
    (hCountCap:0≤CountCap)
    (hCarry:∀q:CC C,|carry X.eval q|≤Ccarry*X.t)
    (hDef:∀q∈Aff,∀i:Fin 2,∀a:Fin 3,∑p:CC C,|defectMatrix X.eval (q,i,a) p|≤Bdef)
    (hCount:(Aff.card:ℝ)≤CountCap*((veryFine X Af T).card+(veryNoise X Ab T).card:ℕ)):
    (∑q∈Aff,(coarseLoss X δ q+|mismatchEnergy X.eval q|+|defectEnergy X.eval q|))≤
      (Ccarry*(Ff+Fc)+2*X.bc*Cf)*fineLinear X Af+
      (Ccarry*(Nn+Nc)+2*X.bc*Cn)*X.t*SN+
      (X.cdc+3*Ccarry^2*Bdef+Ccarry*(Bf+Bn+Bc)+2*X.bc*Bbox)*X.t^2*CountCap*
        ((veryFine X Af T).card+(veryNoise X Ab T).card:ℕ):=by
  have ⟨hf,hn,hc,hd⟩:=actualOldAffectedFourSourcePrice432 X Af Ab Aff hFine hCoarse hBond
    L R hL hNM k W hk hW ht Mfrow Mfcol Mnrow Mncol Efrow Efcol Ecrow Eccol
    hMfrow hMfcol hMnrow hMncol hEfrow hEfcol hEcrow hEccol
    hMFr hMFc hMNr hMNc hEFr hEFc hECr hECc hPathF hPathN hBoxC hCPathF hCPathN hBoxD hOwnF hOwnB
  have hs:X.tc^2≤2:=by
    have hh:=pow_le_pow_left₀ hTc hsmall 2
    rwa [Real.sq_sqrt (by norm_num)] at hh
  have hs':X.tc^4≤8*X.t^2:=by
    have hh:=pow_le_pow_left₀ hTc hTcFit 2
    nlinarith [mul_le_mul_of_nonneg_right hs (sq_nonneg X.tc),mul_le_mul_of_nonneg_left hh (show (0:ℝ)≤2 by norm_num)]
  have h:=actualAffectedJointPrice X Af Ab Aff δ W T Ccarry Bdef Bf Bn Bc Bbox Ff 0 Fc Cf 0 Nn Nc Cn CountCap
    ht hTc hTcFit hcd hbc hCcarry hBdef (by positivity) (by positivity) hCountCap
    hCarry hDef hf hn hc hd hCount (by positivity)
    (by
      have h1:=mul_le_mul_of_nonneg_left hs' hcd
      have h2:=mul_le_mul_of_nonneg_right hTcFit (show 0≤X.bc*Bbox*X.t by positivity)
      nlinarith)
  simpa only [zero_add,add_zero] using h

end
end Step17Source.Occupied.Marked
