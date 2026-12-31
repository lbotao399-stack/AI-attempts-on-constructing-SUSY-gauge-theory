import OriginalActualFineSeedReserve851

/-! The actual fixed pre-L fine and noise M row bounds are used on
the literal clipped coarse native carry, deriving amplitude and smallness
for true direct reserve. No independent hV supplied to this receiver. -/
namespace XuGap.ActualNativeReserveFromCarry851
open ActualPhysicalRowPriceBinding851 ActualPhysicalRowPointwisePrice851
 ActualPhysicalCarryPrice851 ActualNativeCurvatureChord851
 ActualSixPhysicalRows851 ActualFineSeedReserve851
open scoped Matrix BigOperators
noncomputable section
variable {F B C K:Type} [Fintype F] [Fintype B] [Fintype C] [Fintype K]
 [DecidableEq F] [DecidableEq C] {n m:ℕ} [NeZero n] [NeZero m]
variable (X:Input (n:=n) (m:=m) (F:=F) (B:=B) (C:=C) (K:=K))

def carryCap (Lcap:ℝ):ℝ:=max (Real.sqrt X.cdc) Lcap
def fineVcap (Lcap Bfine:ℝ):ℝ:=2*Bfine*(carryCap X Lcap)*X.t
def noiseVcap (Lcap Bnoise:ℝ):ℝ:=2*Bnoise*(carryCap X Lcap)*X.t

omit [Fintype F] [Fintype B] [Fintype C] [Fintype K] [DecidableEq F] [DecidableEq C] [NeZero n] [NeZero m] in
theorem carryCapNonneg (Lcap:ℝ):0≤carryCap X Lcap:=
  (Real.sqrt_nonneg X.cdc).trans (le_max_left _ _)

omit [Fintype B] [Fintype K] [DecidableEq F] [DecidableEq C] in
theorem fineCarryBound (Lcap Bfine:ℝ)(hL:0≤Lcap)(hB:0≤Bfine)
    (_ht:0≤X.t)(hTc:0≤X.tc)(hfit:X.tc≤2*X.t)
    (hell:∀ p:C,∀ a:Fin 3,∑ q:C×Fin 3,|X.ellc (p,a) q| * Real.exp (X.dc p q.1/X.rsel)≤Lcap)
    (hM:∀ p:F,∀ i:Fin 2,∀ a:Fin 3,∑ q:CC C,|X.M (.inl (p,i,a)) q|≤Bfine)
    (p:F)(i:Fin 2)(a:Fin 3):
    |pull X.eval (.inl (p,i,a))|≤fineVcap X Lcap Bfine:=by
  refine (evalPullAbs X hTc Lcap Bfine hL hB hell _ (hM p i a)).trans ?_
  unfold fineVcap carryCap
  have hA:=carryCapNonneg X Lcap
  have h:=mul_le_mul_of_nonneg_left hfit (mul_nonneg hB hA)
  dsimp [carryCap] at h
  nlinarith only [h]

omit [Fintype B] [Fintype K] [DecidableEq F] [DecidableEq C] in
theorem fineReserveFromActualCarry (δ Lcap Bfine:ℝ)
    (hcd:0≤X.cd)(hL:0≤Lcap)(hB:0≤Bfine)
    (ht:0≤X.t)(hTc:0≤X.tc)(hfit:X.tc≤2*X.t)
    (hell:∀ p:C,∀ a:Fin 3,∑ q:C×Fin 3,|X.ellc (p,a) q| * Real.exp (X.dc p q.1/X.rsel)≤Lcap)
    (hM:∀ p:F,∀ i:Fin 2,∀ a:Fin 3,∑ q:CC C,|X.M (.inl (p,i,a)) q|≤Bfine)
    (hpreQuad:24*Bfine*carryCap X Lcap≤Real.sqrt X.cd*δ)
    (hpreLinear:12*Bfine*carryCap X Lcap*Real.sqrt X.cd≤X.bf)(p:F):
    fineDirectReserve X δ p-
      (if X.eval.mask p then 0 else fineVcap X Lcap Bfine*
        (∑ a:Fin 3,|ActualOmittedSecondaryTransportPrice851.e X.fineGroup X.ell p a|))≤fineEnergy X.eval p:=by
  have hv:0≤fineVcap X Lcap Bfine:=by
    unfold fineVcap
    exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hB) (carryCapNonneg X Lcap)) ht
  have hQuad:12*fineVcap X Lcap Bfine≤Real.sqrt X.cd*δ*X.t:=by
    unfold fineVcap
    nlinarith only [mul_le_mul_of_nonneg_right hpreQuad ht]
  have hLin:6*fineVcap X Lcap Bfine*Real.sqrt X.cd≤X.bf*X.t:=by
    unfold fineVcap
    nlinarith only [mul_le_mul_of_nonneg_right hpreLinear ht]
  exact actualFineLower X δ _ hcd hv hQuad hLin (fineCarryBound X Lcap Bfine hL hB ht hTc hfit hell hM) p

end
end XuGap.ActualNativeReserveFromCarry851
#print axioms XuGap.ActualNativeReserveFromCarry851.fineCarryBound
#print axioms XuGap.ActualNativeReserveFromCarry851.fineReserveFromActualCarry
