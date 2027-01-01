import OriginalActualAffectedCoarseBoxPrice851
import OriginalActualAffectedSeedLossAbsorption851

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
noncomputable section
variable {F B C K:Type}[Fintype F][Fintype B][Fintype C][Fintype K]
  [DecidableEq F][DecidableEq B][DecidableEq C]
  {n m:ℕ}[NeZero n][NeZero m]
variable (X:Input (n:=n) (m:=m) (F:=F) (B:=B) (C:=C) (K:=K))

def flaggedOutputSet (Ac:Finset C):Finset C:=by
  classical exact Ac.filter (fun q=>X.tc<chord (X.coarseGroup q))
def thirdOutputSet (Ac:Finset C)(δ:ℝ):Finset C:=by
  classical exact (flaggedOutputSet X Ac).filter (fun q=>δ<chord (X.coarseGroup q))
def flaggedMagnitude (Ac:Finset C):ℝ:=
  ∑ q∈flaggedOutputSet X Ac,chord (X.coarseGroup q)

def directMagnitudeColumn (z:C×Fin 3)(q:C):ℝ:=if z=(q,0) then 1 else 0

theorem directMagnitudeRow (q:C):∑ z:C×Fin 3,|directMagnitudeColumn z q|=1:=by
  classical
  rw [Finset.sum_eq_single (q,0)]
  · simp [directMagnitudeColumn]
  · intro z _ hz; simp [directMagnitudeColumn,hz]
  · simp

theorem directMagnitudeCol (A:Finset C)(z:C×Fin 3):
    ∑ q∈A,|directMagnitudeColumn z q|≤1:=by
  classical
  have h:(∑ q∈A,|directMagnitudeColumn z q|)≤∑ q:C,|directMagnitudeColumn z q|:=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ A) (fun _ _ _=>abs_nonneg _)
  apply h.trans
  rw [Finset.sum_eq_single z.1]
  · unfold directMagnitudeColumn
    split <;> norm_num
  · intro q _ hq
    have hn:z≠(q,0):=by intro he; exact hq (congrArg Prod.fst he).symm
    simp [directMagnitudeColumn,hn]
  · simp

theorem directMagnitudeSource (q:C):
    |chord (X.coarseGroup q)|≤
      ∑ z:C×Fin 3,|directMagnitudeColumn z q| * chord (X.coarseGroup z.1):=by
  classical
  rw [Finset.sum_eq_single (q,0)]
  · simp [directMagnitudeColumn, chord, abs_of_nonneg (Real.sqrt_nonneg _)]
  · intro z _ hz; simp [directMagnitudeColumn,hz]
  · simp

/-- All actual third-range physical output faces together. The source is
exactly the existing direct (10.5) Box bound and the true assigned strong
fine/noise owners. The count of physical Box occurrences is already the
column estimate of ActualCoarseBoxColumnCount851 if supplied from that
geometry. Only the below-threshold part is absorbed against δ<r'_q;
no cost is repeated per flag site or channel. -/
theorem actualThirdMagnitudePrice (Af:Finset F)(Ab:Finset B)(Ac:Finset C)
    (box:C→Finset F)(bd:C→Finset B)(k W δ Lfr Lfc Lnr Lnc:ℝ)
    (hk:0≤k)(hW:0<W)(ht:0≤X.t)(hLfr:0≤Lfr)(hLfc:0≤Lfc)(hLnr:0≤Lnr)(hLnc:0≤Lnc)
    (hBox:∀ z:C×Fin 3,chord (X.coarseGroup z.1)≤fineBoxValue X box k z+noiseBoxValue X bd z)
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
  have hP:=actualCoarseBoxTransport X A Af Ab directMagnitudeColumn
    (fun q=>chord (X.coarseGroup q)) box bd k W 1 1 Lfr Lfc Lnr Lnc
    hk hW.le ht (by norm_num) (by norm_num) hLfr hLfc hLnr hLnc
    (fun q _=>directMagnitudeSource X q)
    (hBox) (fun q _=>(directMagnitudeRow q).le) (directMagnitudeCol A)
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
  have hchord : ∀ q, |chord (X.coarseGroup q)| = chord (X.coarseGroup q) := fun q => abs_of_nonneg (Real.sqrt_nonneg _)
  simp only [one_mul, hchord] at hP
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

/-- The medium reserve is the literal positive coarse row of (10.12),
not a separate numerical energy. Both branches form the exact physical
flagged face roster. -/
theorem flaggedMagnitudeSplit (Ac:Finset C)(δ:ℝ):
    flaggedMagnitude X Ac=
      (∑ q∈mediumSet X Ac δ,chord (X.coarseGroup q))+
      (∑ q∈thirdOutputSet X Ac δ,chord (X.coarseGroup q)):=by
  classical
  unfold flaggedMagnitude thirdOutputSet mediumSet flaggedOutputSet
  -- split the actual thresholded face set into ≤δ and >δ
  simp only [Finset.filter_filter,Finset.sum_filter,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro q _
  by_cases hf:X.tc<chord (X.coarseGroup q)
  · by_cases hδ:chord (X.coarseGroup q)≤δ <;> simp [hf,hδ,not_le]
  · simp [hf]

theorem actualMediumMagnitudePrice (Ac:Finset C)(δ:ℝ):
    (∑ q∈Ac,mediumReserve X δ q)=
      (X.cdc*X.tc/4)*(∑ q∈mediumSet X Ac δ,chord (X.coarseGroup q)):=by
  classical
  unfold mediumReserve mediumSet
  rw [Finset.sum_filter,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro q _
  by_cases h:X.tc<chord (X.coarseGroup q) ∧ chord (X.coarseGroup q)≤δ
  · simp [h]; ring
  · simp [h]

/-- All distinct flagged output magnitudes are paid by actual
positiveOwner, before allocating the half-reserve to loss and seed
count. The coefficient μ is chosen smaller than true row constants. -/
theorem actualPositiveOwnerMagnitude (Af:Finset F)(Ab:Finset B)(Ac:Finset C)
    (δf W δc μ Lfc Lnc:ℝ)(hμ:0≤μ)(ht:0≤X.t)(hW:0<W)(hcd:0≤X.cd)(hbf:0≤X.bf)(hκ:0≤X.κ)
    (hLfc:0≤Lfc)(hLnc:0≤Lnc)
    (hMedium:μ*X.t≤X.cdc*X.tc/4)(hFine:μ*(2*Lfc)≤X.bf/4)
    (hNoise:μ*(Lnc/W)≤X.κ/4)
    (hLarge:X.t*(∑ q∈thirdOutputSet X Ac δc,chord (X.coarseGroup q))≤
      2*Lfc*fineLinear X Af+(Lnc/W)*noiseSquares X Ab W):
    μ*X.t*flaggedMagnitude X Ac≤positiveOwner X Af Ab Ac δf W δc:=by
  have hf0:0≤fineLinear X Af:=mul_nonneg ht (Finset.sum_nonneg (fun _ _=>Real.sqrt_nonneg _))
  have hn0:0≤noiseSquares X Ab W:=Finset.sum_nonneg (fun _ _=>sq_nonneg _)
  have hm0:0≤∑ q∈mediumSet X Ac δc,chord (X.coarseGroup q):=Finset.sum_nonneg (fun _ _=>Real.sqrt_nonneg _)
  have hw0:0≤∑ p∈Af,weakSeedReserve X δf p:=by
    apply Finset.sum_nonneg
    intro p _
    unfold weakSeedReserve
    split
    · split <;> positivity
    · exact le_rfl
  have hl:=mul_le_mul_of_nonneg_left hLarge hμ
  have hf:=mul_le_mul_of_nonneg_right hFine hf0
  have hn:=mul_le_mul_of_nonneg_right hNoise hn0
  have hm:=mul_le_mul_of_nonneg_right hMedium hm0
  rw [flaggedMagnitudeSplit X Ac δc, mul_add]
  unfold positiveOwner
  rw [actualNoiseReserveSquares X,actualMediumMagnitudePrice X]
  unfold fineLinear at *
  have h1 : X.bf / 4 * (X.t * ∑ p ∈ S X ∩ Af, chord (X.fineGroup p)) = X.bf * X.t / 4 * ∑ p ∈ S X ∩ Af, chord (X.fineGroup p) := by ring
  have h2 : μ * (2 * Lfc * (X.t * ∑ p ∈ S X ∩ Af, chord (X.fineGroup p)) + Lnc / W * noiseSquares X Ab W) = μ * (2 * Lfc) * (X.t * ∑ p ∈ S X ∩ Af, chord (X.fineGroup p)) + μ * (Lnc / W) * noiseSquares X Ab W := by ring
  have h3 : μ * (X.t * ∑ q ∈ thirdOutputSet X Ac δc, chord (X.coarseGroup q)) = μ * X.t * ∑ q ∈ thirdOutputSet X Ac δc, chord (X.coarseGroup q) := by ring
  linarith only [hl,hf,hn,hm,hw0,h1,h2,h3]

/-- Keep the true seed price and ALL output magnitudes simultaneously
from the same positiveOwner after half loss. Smaller fixed fractions,
no duplicate numerical row and no independent seed bound. -/
theorem actualRawOwnerSeedAndMagnitude (Af:Finset F)(Ab:Finset B)(Ac:Finset C)(Ak:Finset K)
    (δf W δc c μ:ℝ)(N:ℕ)
    (hRaw:positiveOwner X Af Ab Ac δf W δc-lossOwner X Ac δc≤rawOwner X Af Ab Ac Ak)
    (hPos:c*X.t^2*(N:ℝ)≤positiveOwner X Af Ab Ac δf W δc)
    (hMag:μ*X.t*flaggedMagnitude X Ac≤positiveOwner X Af Ab Ac δf W δc)
    (hLoss:lossOwner X Ac δc≤positiveOwner X Af Ab Ac δf W δc/2+c/4*X.t^2*(N:ℝ)):
    c/8*X.t^2*(N:ℝ)+μ/8*X.t*flaggedMagnitude X Ac≤rawOwner X Af Ab Ac Ak:=by
  linarith only [hRaw,hPos,hMag,hLoss]

end
end XuGap.ActualOwnerAllFlaggedMagnitude851
#print axioms XuGap.ActualOwnerAllFlaggedMagnitude851.actualThirdMagnitudePrice
#print axioms XuGap.ActualOwnerAllFlaggedMagnitude851.actualPositiveOwnerMagnitude
#print axioms XuGap.ActualOwnerAllFlaggedMagnitude851.actualRawOwnerSeedAndMagnitude
