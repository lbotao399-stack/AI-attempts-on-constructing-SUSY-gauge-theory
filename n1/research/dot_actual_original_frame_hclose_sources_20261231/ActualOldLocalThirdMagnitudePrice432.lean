import OriginalActualOwnerAllFlaggedMagnitude851
import ActualOldLocalAffectedCoarseBoxTransport432

/-! Same direct physical third magnitude only owner-local hBox. Source-only. -/
namespace XuGap.ActualOwnerAllFlaggedMagnitude851
open ActualPhysicalRowPriceBinding851 ActualNativeCurvatureChord851
  ActualNativeOwnerSeedCount851 ActualCompleteFineReserve851 ActualOwnerFineAbsorption851
  ActualNativeOwnerRawReserve851 ActualNativeNoiseReserve851
  ActualVeryLargeSeedPrice851 ActualAffectedCoarseBoxPrice851
  ActualAffectedSeedLossAbsorption851 ActualOwnerSeedAbsorption851
open scoped BigOperators
noncomputable section
variable {F B C K:Type}[Fintype F][Fintype B][Fintype C][Fintype K]
  [DecidableEq F][DecidableEq B][DecidableEq C]
  {n m:ℕ}[NeZero n][NeZero m]
variable (X:Input (n:=n) (m:=m) (F:=F) (B:=B) (C:=C) (K:=K))

theorem actualOldThirdMagnitudePriceLocal432 (Af:Finset F)(Ab:Finset B)(Ac:Finset C)
    (box:C→Finset F)(bd:C→Finset B)(k W δ Lfr Lfc Lnr Lnc:ℝ)
    (hk:0≤k)(hW:0<W)(ht:0≤X.t)(hLfr:0≤Lfr)(hLfc:0≤Lfc)(hLnr:0≤Lnr)(hLnc:0≤Lnc)
    (hBox:∀ z:C×Fin 3,z.1∈Ac→chord (X.coarseGroup z.1)≤fineBoxValue X box k z+noiseBoxValue X bd z)
    (hFr:∀ z:C×Fin 3,∑ p:F,|fineBoxCoef box k p z|≤Lfr)
    (hFc:∀ p∈Af,X.t<chord (X.fineGroup p) → ∑ z:C×Fin 3,|fineBoxCoef box k p z|≤Lfc)
    (hNr:∀ z:C×Fin 3,∑ b:B,|noiseBoxCoef bd b z|≤Lnr)
    (hNc:∀ b∈Ab,2*W*X.t<chord (X.noiseGroup b) → ∑ z:C×Fin 3,|noiseBoxCoef bd b z|≤Lnc)
    (hOwnF:∀ q∈Ac,∀ p∈box q,X.t<chord (X.fineGroup p)→p∈Af)
    (hOwnB:∀ q∈Ac,∀ b∈bd q,2*W*X.t<chord (X.noiseGroup b)→b∈Ab)
    (hsmall:X.t*Lfr+(2*W*X.t)*Lnr≤δ/2):
    X.t*(∑ q∈thirdOutputSet X Ac δ,chord (X.coarseGroup q))≤
      2*Lfc*fineLinear X Af+(Lnc/W)*noiseSquares X Ab W:=by
  classical
  let A:=thirdOutputSet X Ac δ
  have hA : A⊆Ac:=by
    intro q hq
    have hq' : q∈(flaggedOutputSet X Ac).filter (fun q=>δ<chord (X.coarseGroup q)):=by
      simpa [A,thirdOutputSet] using hq
    have hq'' : q∈Ac.filter (fun q=>X.tc<chord (X.coarseGroup q)):=by
      simpa [flaggedOutputSet] using (Finset.mem_filter.mp hq').1
    exact (Finset.mem_filter.mp hq'').1
  have hP:=actualOldCoarseBoxTransportLocal432 X A Af Ab directMagnitudeColumn
    (fun q=>chord (X.coarseGroup q)) box bd k W 1 1 Lfr Lfc Lnr Lnc
    hk hW.le ht (by norm_num) (by norm_num) hLfr hLfc hLnr hLnc
    (fun q _=>directMagnitudeSource X q)
    (by
      intro q hq z hz
      have he:z=(q,0):=by by_contra hh; exact hz (by simp [directMagnitudeColumn,hh])
      subst z
      exact hBox (q,0) (hA hq)) (fun q _=>(directMagnitudeRow q).le) (directMagnitudeCol A)
    hFr hFc hNr hNc
    (by
      intro q hq p hp hstrong z
      by_cases hz:z=(q,0)
      · subst z
        have hnp:p∉box q:=fun he=>hp (hOwnF q (hA hq) p he hstrong)
        exact Or.inr (by simp [fineBoxCoef,hnp])
      · exact Or.inl (by simp [directMagnitudeColumn,hz]))
    (by
      intro q hq b hb hstrong z
      by_cases hz:z=(q,0)
      · subst z
        have hnb:b∉bd q:=fun he=>hb (hOwnB q (hA hq) b he hstrong)
        exact Or.inr (by simp [noiseBoxCoef,hnb])
      · exact Or.inl (by simp [directMagnitudeColumn,hz]))
  simp only [one_mul,abs_of_nonneg (Real.sqrt_nonneg _)] at hP
  have hδ:δ*(A.card:ℝ)≤∑ q∈A,chord (X.coarseGroup q):=by
    calc
      _=∑ _q∈A,δ:=by simp [Finset.sum_const,nsmul_eq_mul,mul_comm]
      _≤_:=Finset.sum_le_sum (by
        intro q hq
        have hq' : q∈(flaggedOutputSet X Ac).filter (fun q=>δ<chord (X.coarseGroup q)):=by
          simpa [A,thirdOutputSet] using hq
        exact (Finset.mem_filter.mp hq').2.le)
  have hsmall':(X.t*Lfr+(2*W*X.t)*Lnr)*(A.card:ℝ)≤
      (∑ q∈A,chord (X.coarseGroup q))/2:=by
    have h:=mul_le_mul_of_nonneg_right hsmall (Nat.cast_nonneg A.card)
    linarith only [h,hδ]
  have hLarge:(∑ q∈A,chord (X.coarseGroup q))≤
      2*Lfc*(∑ p∈S X∩Af,chord (X.fineGroup p))+
      2*Lnc*(∑ b∈veryNoise X Ab (2*W*X.t),chord (X.noiseGroup b)):=by
    nlinarith only [hP,hsmall']
  have hw:=noiseLinearToSquares X Ab W hW ht
  have hn:=mul_le_mul_of_nonneg_left hw (show 0≤2*Lnc by positivity)
  have hh:=mul_le_mul_of_nonneg_left hLarge ht
  have hscale:2*Lnc*(1/(2*W))=Lnc/W:=by field_simp [hW.ne'] <;> ring
  have hn':2*Lnc*(X.t*(∑ b∈veryNoise X Ab (2*W*X.t),chord (X.noiseGroup b)))≤
      (Lnc/W)*noiseSquares X Ab W:=by
    calc
      _≤_:=hn
      _=_:=by rw [←mul_assoc,hscale]
  unfold fineLinear
  nlinarith only [hh,hn']


end
end XuGap.ActualOwnerAllFlaggedMagnitude851
