import OriginalActualVeryLargeSeedPrice851
import OriginalActualOwnerLossPartition851
import OriginalActualOwnerSeedAbsorption851

/-! Original (10.14) actual affine scale absorption on one owner.
Fine linear, noise quadratic, the two very-large counts are the literal
physical ingredients. The coefficient bounds encode precisely pre-L
fine, post-L W0 noise, and delayed r^4 t/Tlarge smallness. -/
namespace XuGap.ActualAffectedSeedLossAbsorption851
open ActualPhysicalRowPriceBinding851 ActualNativeCurvatureChord851
 ActualNativeOwnerSeedCount851 ActualCompleteFineReserve851 ActualOwnerFineAbsorption851
 ActualNativeOwnerRawReserve851 ActualNativeNoiseReserve851 ActualVeryLargeSeedPrice851
open scoped BigOperators
noncomputable section
variable {F B C K:Type}[Fintype F][Fintype B][Fintype C][Fintype K][DecidableEq F][DecidableEq C]
 {n m:ℕ}[NeZero n][NeZero m]
variable (X:Input (n:=n) (m:=m) (F:=F) (B:=B) (C:=C) (K:=K))

omit [Fintype F] [Fintype B] [Fintype C] [Fintype K] [DecidableEq F] [DecidableEq C] [NeZero n] [NeZero m] in
theorem actualNoiseReserveSquares (A:Finset B)(W:ℝ):
    ∑ b∈A,noiseReserve X W b=(X.κ/4)*noiseSquares X A W:=by
  classical
  unfold noiseSquares noiseSeedSet
  rw [Finset.mul_sum,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro b _
  unfold noiseReserve
  by_cases h:W*X.t≤chord (X.noiseGroup b)
  · simp [h]; ring
  · simp [h]

omit [Fintype B] [Fintype C] [Fintype K] [DecidableEq C] [NeZero m] in
theorem affectedPriceAbsorb (Af:Finset F)(Ab:Finset B)(W T Cf Cn Ca Loss:ℝ)
    (ht:0≤X.t)(hW:0<W)(hT:0<T)(htT:X.t≤T)(hWT:W*X.t≤T)
    (_hCf:0≤Cf)(hCn:0≤Cn)(_hCa:0≤Ca)(hbf:0≤X.bf)(hκ:0≤X.κ)
    (hFine:Cf≤X.bf/16)(hNoise:Cn/(2*W)≤X.κ/16)
    (hLargeFine:Ca*X.t≤(X.bf/16)*T)
    (hLargeNoise:Ca*X.t^2≤(X.κ/16)*T^2)
    (hLoss:Loss≤Cf*fineLinear X Af+Cn*X.t*(∑ b∈veryNoise X Ab (2*W*X.t),chord (X.noiseGroup b))+
      Ca*X.t^2*((veryFine X Af T).card:ℝ)+Ca*X.t^2*((veryNoise X Ab T).card:ℝ)):
    Loss≤(X.bf/8)*fineLinear X Af+(X.κ/8)*noiseSquares X Ab W:=by
  have hf0:0≤fineLinear X Af:=mul_nonneg ht (Finset.sum_nonneg (fun p _=>Real.sqrt_nonneg _))
  have hn0:0≤noiseSquares X Ab W:=Finset.sum_nonneg (fun p _=>sq_nonneg _)
  have hf:=mul_le_mul_of_nonneg_right hFine hf0
  have hn1:=mul_le_mul_of_nonneg_left (noiseLinearToSquares X Ab W hW ht) hCn
  have hn2:=mul_le_mul_of_nonneg_right hNoise hn0
  have hN: Cn*(1/(2*W))=Cn/(2*W):=by ring
  rw [←mul_assoc Cn (1/(2*W)),hN] at hn1
  have hnn: Cn*X.t*(∑ b∈veryNoise X Ab (2*W*X.t),chord (X.noiseGroup b))≤(X.κ/16)*noiseSquares X Ab W:=by
    nlinarith only [hn1,hn2]
  have hf1:=mul_le_mul_of_nonneg_right hLargeFine (mul_nonneg ht (Nat.cast_nonneg ((veryFine X Af T).card)))
  have hf2:=mul_le_mul_of_nonneg_left (veryFineCount X Af T ht htT) (show 0≤X.bf/16 by positivity)
  have hff:Ca*X.t^2*((veryFine X Af T).card:ℝ)≤(X.bf/16)*fineLinear X Af:=by nlinarith only [hf1,hf2]
  have hn3:=mul_le_mul_of_nonneg_right hLargeNoise (Nat.cast_nonneg ((veryNoise X Ab T).card))
  have hn4:=mul_le_mul_of_nonneg_left (veryNoiseCount X Ab W T hT.le hWT) (show 0≤X.κ/16 by positivity)
  have hnn2:Ca*X.t^2*((veryNoise X Ab T).card:ℝ)≤(X.κ/16)*noiseSquares X Ab W:=by nlinarith only [hn3,hn4]
  linarith only [hLoss,hf,hnn,hff,hnn2]

/-- No loss is charged twice. Affected reserve from (10.14) plus the
true small unaffected total is at most half the full positive reserve
plus the delayed small per-seed loss. This is the final raw local
absorption, before (11.2) affine and Gaussian normalization. -/
theorem actualOwnerJointLossAbsorb (Af:Finset F)(Ab:Finset B)(Ac:Finset C)
    (δf W δc c LossAff LossWeak:ℝ)(N:ℕ)(hcd:0≤X.cd)(hcdc:0≤X.cdc)(htc:0≤X.tc)
    (hAff:LossAff≤(X.bf/8)*fineLinear X Af+(X.κ/8)*noiseSquares X Ab W)
    (hWeak:LossWeak≤c/4*X.t^2*(N:ℝ))
    (hLoss:lossOwner X Ac δc≤LossAff+LossWeak):
    lossOwner X Ac δc≤positiveOwner X Af Ab Ac δf W δc/2+c/4*X.t^2*(N:ℝ):=by
  have hw:0≤∑ p∈Af,weakSeedReserve X δf p:=by
    apply Finset.sum_nonneg
    intro p _
    unfold weakSeedReserve
    split
    · split <;> positivity
    · exact le_rfl
  have hm:0≤∑ q∈Ac,mediumReserve X δc q:=by
    apply Finset.sum_nonneg
    intro q _
    unfold mediumReserve
    split
    · have h0:0≤chord (X.coarseGroup q):=Real.sqrt_nonneg _
      positivity
    · exact le_rfl
  unfold positiveOwner fineLinear at *
  rw [actualNoiseReserveSquares X Ab W]
  linarith only [hAff,hWeak,hLoss,hw,hm]

end
end XuGap.ActualAffectedSeedLossAbsorption851
#print axioms XuGap.ActualAffectedSeedLossAbsorption851.actualNoiseReserveSquares
#print axioms XuGap.ActualAffectedSeedLossAbsorption851.affectedPriceAbsorb
#print axioms XuGap.ActualAffectedSeedLossAbsorption851.actualOwnerJointLossAbsorb
