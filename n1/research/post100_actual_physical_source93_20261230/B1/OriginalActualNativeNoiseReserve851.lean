import OriginalActualNativeReserveFromCarry851

/-! Same actual native coarse carry and actual V Q^{-1} noise.
The row remains quadratic on both weak and strong noise branches;
there is no replacement by clipped fine chord. -/
namespace XuGap.ActualNativeNoiseReserve851
open ActualPhysicalRowPriceBinding851 ActualPhysicalRowPointwisePrice851
 ActualPhysicalCarryPrice851 ActualNativeCurvatureChord851
 ActualSixPhysicalRows851 ActualNativeReserveFromCarry851
open scoped BigOperators Matrix
noncomputable section
variable {F B C K:Type} [Fintype F] [Fintype B] [Fintype C] [Fintype K]
 [DecidableEq F] [DecidableEq C] {n m:ℕ} [NeZero n] [NeZero m]
variable (X:Input (n:=n) (m:=m) (F:=F) (B:=B) (C:=C) (K:=K))

def noiseReserve (δ:ℝ)(b:B):ℝ:=
  if δ*X.t≤chord (X.noiseGroup b) then X.κ*chord (X.noiseGroup b)^2/4 else 0

omit [Fintype B] [Fintype K] [DecidableEq F] [DecidableEq C] in
theorem noiseCarryBound (Lcap Bnoise:ℝ)(hL:0≤Lcap)(hB:0≤Bnoise)
    (hTc:0≤X.tc)(hfit:X.tc≤2*X.t)
    (hell:∀ p:C,∀ a:Fin 3,∑ q:C×Fin 3,|X.ellc (p,a) q| * Real.exp (X.dc p q.1/X.rsel)≤Lcap)
    (hM:∀ b:B,∀ a:Fin 3,∑ q:CC C,|X.M (.inr (b,a)) q|≤Bnoise)
    (b:B)(a:Fin 3):
    |pull X.eval (.inr (b,a))|≤noiseVcap X Lcap Bnoise:=by
  refine (evalPullAbs X hTc Lcap Bnoise hL hB hell _ (hM b a)).trans ?_
  unfold noiseVcap carryCap
  have hA:=carryCapNonneg X Lcap
  have h:=mul_le_mul_of_nonneg_left hfit (mul_nonneg hB hA)
  dsimp [carryCap] at h
  nlinarith only [h]

omit [Fintype B] [Fintype K] [DecidableEq F] [DecidableEq C] in
theorem actualNoiseReserve (δ Lcap Bnoise:ℝ)(hκ:0≤X.κ)(hL:0≤Lcap)(hB:0≤Bnoise)
    (ht:0≤X.t)(hTc:0≤X.tc)(hfit:X.tc≤2*X.t)
    (hell:∀ p:C,∀ a:Fin 3,∑ q:C×Fin 3,|X.ellc (p,a) q| * Real.exp (X.dc p q.1/X.rsel)≤Lcap)
    (hM:∀ b:B,∀ a:Fin 3,∑ q:CC C,|X.M (.inr (b,a)) q|≤Bnoise)
    (hpreQuad:24*Bnoise*carryCap X Lcap≤Real.sqrt X.κ*δ)(b:B):
    noiseReserve X δ b≤noiseEnergy X.eval b:=by
  have hv:0≤noiseVcap X Lcap Bnoise:=by
    unfold noiseVcap
    exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hB) (carryCapNonneg X Lcap)) ht
  have hQuad:12*noiseVcap X Lcap Bnoise≤Real.sqrt X.κ*δ*X.t:=by
    unfold noiseVcap
    nlinarith only [mul_le_mul_of_nonneg_right hpreQuad ht]
  rw [evalNoiseRow X b hκ]
  unfold noiseReserve
  by_cases hs:δ*X.t≤chord (X.noiseGroup b)
  · rw [if_pos hs]
    have h:=physicalQuadraticStrong (Real.sqrt X.κ) (noiseVcap X Lcap Bnoise) δ X.t
      (Real.sqrt_nonneg _) hv (X.noiseGroup b)
      (fun a=>pull X.eval (.inr (b,a))) (noiseCarryBound X Lcap Bnoise hL hB hTc hfit hell hM b) hs hQuad
    simpa only [Real.sq_sqrt hκ] using h
  · rw [if_neg hs]
    exact directQuadraticNonneg (Real.sqrt X.κ) (X.noiseGroup b) (fun a=>pull X.eval (.inr (b,a)))

end
end XuGap.ActualNativeNoiseReserve851
#print axioms XuGap.ActualNativeNoiseReserve851.noiseCarryBound
#print axioms XuGap.ActualNativeNoiseReserve851.actualNoiseReserve
