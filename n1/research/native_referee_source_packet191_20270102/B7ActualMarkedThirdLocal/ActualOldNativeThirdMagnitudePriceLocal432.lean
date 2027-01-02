import OriginalActualOwnerAllFlaggedMagnitude851
import ActualOldNativeAffectedJointFromActualRows432

/-! Literal actual owner reserve for the sum of its distinct flagged
coarse face chords. The third-range sum is obtained from the existing
actual (10.5) coarse Box transport, with the physical direct coordinate
column; no new independent magnitude or volume price. The seed and
magnitude reserves share the leftover positiveOwner after (10.14).
Source-only candidate: the existing actual Box/column/owner numerical
hypotheses remain explicit and must come from the bounded real source. -/
namespace XuGap.ActualOwnerAllFlaggedMagnitude851
open ActualPhysicalRowPriceBinding851 ActualNativeCurvatureChord851
  ActualNativeOwnerSeedCount851 ActualCompleteFineReserve851 ActualOwnerFineAbsorption851
  ActualNativeOwnerRawReserve851 ActualNativeNoiseReserve851
  ActualVeryLargeSeedPrice851 ActualAffectedCoarseBoxPrice851
  ActualAffectedSeedLossAbsorption851 ActualOwnerSeedAbsorption851
open scoped BigOperators
open ActualAffectedLossFromRows851
noncomputable section
variable {F B C K:Type}[Fintype F][Fintype B][Fintype C][Fintype K]
  [DecidableEq F][DecidableEq B][DecidableEq C]
  {n m:ℕ}[NeZero n][NeZero m]
variable (X:Input (n:=n) (m:=m) (F:=F) (B:=B) (C:=C) (K:=K))

theorem actualThirdMagnitudePriceLocal432 (Af:Finset F)(Ab:Finset B)(Ac:Finset C)
    (box:C→Finset F)(bd:C→Finset B)(k W δ Lfr Lfc Lnr Lnc:ℝ)
    (hk:0≤k)(hW:0<W)(ht:0≤X.t)(hLfr:0≤Lfr)(hLfc:0≤Lfc)(hLnr:0≤Lnr)(hLnc:0≤Lnc)
    (hBox:∀ q∈Ac,∀a:Fin 3,chord (X.coarseGroup q)≤fineBoxValue X box k (q,a)+noiseBoxValue X bd (q,a))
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
  have hP0:=actualAffectedDirectCoarseChordPrice432 X Af Ab A box bd k W Lfr Lfc Lnr Lnc
    hk hW.le ht hLfr hLfc hLnr hLnc
    (fun q hq a=>hBox q (hA hq) a) hFr hFc hNr hNc
    (fun q hq=>hOwnF q (hA hq)) (fun q hq=>hOwnB q (hA hq))
  unfold coarseChordTerm at hP0
  have hP:(∑q∈A,chord (X.coarseGroup q))≤
      (X.t*Lfr+(2*W*X.t)*Lnr)*(A.card:ℝ)+
      Lfc*(∑p∈S X∩Af,chord (X.fineGroup p))+
      Lnc*(∑b∈veryNoise X Ab (2*W*X.t),chord (X.noiseGroup b)):=by
    nlinarith only [hP0]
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
#print axioms XuGap.ActualOwnerAllFlaggedMagnitude851.actualThirdMagnitudePriceLocal432
