import ActualOldLocalAffectedCoarseBoxTransport432
import ActualOldRegisteredBoxColumnPrice432
import OriginalActualAffectedLossFromRows851
import OriginalActualOwnerAllFlaggedMagnitude851

/-! Actual relative affected coarse mismatch and direct coarse-loss sources.
Apply the literal selected local Box only where the true coarse coefficient
is nonzero, preserving exactly one row/column sum and all six output slots.
Source-only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualPhysicalRowPriceBinding851
  XuGap.ActualNativeCurvatureChord851 XuGap.ActualSixPhysicalRows851
  XuGap.ActualAffectedCoarseBoxPrice851 XuGap.ActualAffectedNativeCoarseSource851
  XuGap.ActualAffectedNativeFineBound851 XuGap.ActualAffectedLossFromRows851
  XuGap.ActualOwnerAllFlaggedMagnitude851 XuGap.ActualCompleteFineReserve851 XuGap.ActualVeryLargeSeedPrice851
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

theorem actualOldAffectedCoarseAbsPrice432(Lrow Lcol:ℝ)(hLr:0≤Lrow)(hLc:0≤Lcol)
    (hellr:∀p:C,∀c:Fin 3,∑ z:C×Fin 3,|X.ellc (p,c) z|≤Lrow)
    (hellc:∀z:C×Fin 3,∑ p:C×Fin 3,|X.ellc p z|≤Lcol)
    (hBox:∀q∈affectedSlots Aff,∀z:C×Fin 3,coarseCoef X z q≠0→
      chord (X.coarseGroup z.1)≤fineBoxValue X box k z+noiseBoxValue X bd z)
    (hPathF:∀q∈affectedSlots Aff,∀p:F,p∉Af→X.t<chord (X.fineGroup p)→∀z:C×Fin 3,
      coarseCoef X z q=0 ∨ fineBoxCoef box k p z=0)
    (hPathN:∀q∈affectedSlots Aff,∀b:B,b∉Ab→2*W*X.t<chord (X.noiseGroup b)→∀z:C×Fin 3,
      coarseCoef X z q=0 ∨ noiseBoxCoef bd b z=0):
    coarseAbsTerm X Aff≤
      (X.t*(max (Real.sqrt X.cdc) Lrow*Rf)+(2*W*X.t)*(max (Real.sqrt X.cdc) Lrow*4))*(6*(Aff.card:ℝ))
      +((Real.sqrt X.cdc+Lcol)*Cf)*SF+((Real.sqrt X.cdc+Lcol)*Cn)*SN:=by
  classical
  let A:=affectedSlots Aff
  have h:=actualOldCoarseBoxTransportLocal432 X A Af Ab (coarseCoef X) X.eval.coarse box bd
    k W (max (Real.sqrt X.cdc) Lrow) (Real.sqrt X.cdc+Lcol) Rf Cf 4 Cn hk hW ht
    (le_trans (Real.sqrt_nonneg _) (le_max_left _ _)) (add_nonneg (Real.sqrt_nonneg _) hLc)
    (by positivity) (by positivity) (by norm_num) (by norm_num)
    (fun q _=>actualCoarseSource X q) hBox
    (fun q _=>coarseCoefRow X q Lrow hellr)
    (fun z=>(Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _=>abs_nonneg _)).trans
      (coarseCoefColumn X z Lcol hellc))
    (actualOldRegisteredFineBoxRow432 L R hL hNM k hk)
    (fun p _ _=>actualOldRegisteredBoxFineColumn432 X hFine hCoarse L R k hk p)
    actualOldRegisteredBoxNoiseRow432
    (fun b _ _=>actualOldRegisteredBoxNoiseColumn432 X hBond hCoarse b)
    hPathF hPathN
  have hcard:(A.card:ℝ)=6*(Aff.card:ℝ):=by
    simp [A,affectedSlots,Finset.card_product,Fintype.card_prod]
    ring
  rw [hcard] at h
  unfold coarseAbsTerm
  linarith only [h]

theorem actualOldAffectedCoarseChordPrice432
    (hBox:∀q∈Aff,∀z:C×Fin 3,z.1=q→
      chord (X.coarseGroup z.1)≤fineBoxValue X box k z+noiseBoxValue X bd z)
    (hOwnF:∀q∈Aff,∀p∈box q,X.t<chord (X.fineGroup p)→p∈Af)
    (hOwnB:∀q∈Aff,∀b∈bd q,2*W*X.t<chord (X.noiseGroup b)→b∈Ab):
    coarseChordTerm X Aff≤(X.t*Rf+(2*W*X.t)*4)*(Aff.card:ℝ)+Cf*SF+Cn*SN:=by
  classical
  have h:=actualOldCoarseBoxTransportLocal432 X Aff Af Ab directMagnitudeColumn
    (fun q=>chord (X.coarseGroup q)) box bd k W 1 1 Rf Cf 4 Cn hk hW ht
    (by norm_num) (by norm_num) (by positivity) (by positivity) (by norm_num) (by norm_num)
    (fun q _=>directMagnitudeSource X q)
    (by
      intro q hq z hz
      have he:z=(q,0):=by by_contra h';exact hz (by simp [directMagnitudeColumn,h'])
      exact hBox q hq z (congrArg Prod.fst he))
    (fun q _=>(directMagnitudeRow q).le) (directMagnitudeCol Aff)
    (actualOldRegisteredFineBoxRow432 L R hL hNM k hk)
    (fun p _ _=>actualOldRegisteredBoxFineColumn432 X hFine hCoarse L R k hk p)
    actualOldRegisteredBoxNoiseRow432
    (fun b _ _=>actualOldRegisteredBoxNoiseColumn432 X hBond hCoarse b)
    (by
      intro q hq p hp hs z
      by_cases hz:z=(q,0)
      · subst z
        exact Or.inr (by simp [fineBoxCoef,show p∉box q from fun h=>hp (hOwnF q hq p h hs)])
      · exact Or.inl (by simp [directMagnitudeColumn,hz]))
    (by
      intro q hq b hb hs z
      by_cases hz:z=(q,0)
      · subst z
        exact Or.inr (by simp [noiseBoxCoef,show b∉bd q from fun h=>hb (hOwnB q hq b h hs)])
      · exact Or.inl (by simp [directMagnitudeColumn,hz]))
  simp only [one_mul,abs_of_nonneg (Real.sqrt_nonneg _)] at h
  unfold coarseChordTerm
  linarith only [h]

end
end Step17Source.Occupied.Marked
