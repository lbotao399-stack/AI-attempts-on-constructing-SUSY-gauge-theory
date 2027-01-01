import OriginalActualNativeOwnerSeedCount851
import OriginalActualVeryLargeSeedPrice851

/-! True original local seed price arithmetic. The bounded-sharing count
of actual output flags is an explicit incidence input, not a fake
independent seed. Absorption keeps the positive spare after charging
real fine linear and noise quadratic large-input reserves. -/
namespace XuGap.ActualOwnerSeedAbsorption851
open ActualPhysicalRowPriceBinding851 ActualNativeCurvatureChord851
 ActualCompleteFineReserve851 ActualNativeOwnerSeedCount851 ActualOwnerFineAbsorption851
 ActualNativeOwnerRawReserve851 ActualNativeNoiseReserve851 ActualVeryLargeSeedPrice851
open scoped BigOperators
noncomputable section
variable {F B C K:Type}[Fintype F][Fintype B][Fintype C][Fintype K][DecidableEq F][DecidableEq C]
 {n m:ℕ}[NeZero n][NeZero m]
variable (X:Input (n:=n) (m:=m) (F:=F) (B:=B) (C:=C) (K:=K))

def rootCount (Af:Finset F)(Ab:Finset B)(Ac:Finset C)(δf δb δc:ℝ):ℕ:=
  (weakFineSet X Af δf).card+(S X∩Af).card+(noiseSeedSet X Ab δb).card+(mediumSet X Ac δc).card

omit [Fintype B] [Fintype C] [Fintype K] [DecidableEq C] in
theorem actualPositiveOwnerCount (Af:Finset F)(Ab:Finset B)(Ac:Finset C)(δf δb δc c share:ℝ)(N:ℕ)
    (hcd:0≤X.cd)(hbf:0≤X.bf)(hκ:0≤X.κ)(hcdc:0≤X.cdc)(ht:0≤X.t)(htc:0≤X.tc)
    (hδf:0≤δf)(hδb:0≤δb)(hc:0≤c)
    (hshare:(N:ℝ)≤share*(rootCount X Af Ab Ac δf δb δc:ℝ))
    (hW:c*share≤X.cd*δf^2/4)(hF:c*share≤X.bf/4)(hB:c*share≤X.κ*δb^2/4)
    (hC:c*share*X.t^2≤X.cdc/4*X.tc^2):
    c*X.t^2*(N:ℝ)≤positiveOwner X Af Ab Ac δf δb δc:=by
  have hw:=weakFinePrice X Af δf hcd ht hδf
  have hf:=strongFinePrice X Af hbf ht
  have hn:=noiseSeedPrice X Ab δb hκ ht hδb
  have hm:=mediumPrice X Ac δc hcdc htc
  have hW':=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hW (sq_nonneg X.t)) (Nat.cast_nonneg ((weakFineSet X Af δf).card))
  have hF':=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hF (sq_nonneg X.t)) (Nat.cast_nonneg ((S X∩Af).card))
  have hB':=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hB (sq_nonneg X.t)) (Nat.cast_nonneg ((noiseSeedSet X Ab δb).card))
  have hC':=mul_le_mul_of_nonneg_right hC (Nat.cast_nonneg ((mediumSet X Ac δc).card))
  have hh:=mul_le_mul_of_nonneg_left hshare (mul_nonneg hc (sq_nonneg X.t))
  unfold positiveOwner rootCount at *
  push_cast at hh
  nlinarith only [hw,hf,hn,hm,hW',hF',hB',hC',hh]

/-- Original weak and strong row reserve split. The true physical
loss price has already been obtained on this owner; the no-hole
Gaussian and later component factor are not included here. -/
theorem actualRawOwnerSeedAbsorb (Af:Finset F)(Ab:Finset B)(Ac:Finset C)(Ak:Finset K)
    (δf δb δc c:ℝ)(N:ℕ)
    (hRaw:positiveOwner X Af Ab Ac δf δb δc-lossOwner X Ac δc≤rawOwner X Af Ab Ac Ak)
    (hPos:c*X.t^2*(N:ℝ)≤positiveOwner X Af Ab Ac δf δb δc)
    (hLoss:lossOwner X Ac δc≤positiveOwner X Af Ab Ac δf δb δc/2+c/4*X.t^2*(N:ℝ)):
    c/4*X.t^2*(N:ℝ)≤rawOwner X Af Ab Ac Ak:=by
  linarith only [hRaw,hPos,hLoss]

end
end XuGap.ActualOwnerSeedAbsorption851
#print axioms XuGap.ActualOwnerSeedAbsorption851.actualPositiveOwnerCount
#print axioms XuGap.ActualOwnerSeedAbsorption851.actualRawOwnerSeedAbsorb
