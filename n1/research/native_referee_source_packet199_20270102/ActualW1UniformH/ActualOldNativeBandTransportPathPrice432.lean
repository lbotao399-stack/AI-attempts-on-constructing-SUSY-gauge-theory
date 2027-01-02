import ActualOldNativeBandErrorEnvelopeFactor432
import ActualOldNativeBandFourierBudgetProduct432
import ActualOldNativeFirstW1CorrectorFullRow432
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualNativeGroupedPathPrice851
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualNativeSignedPathStokes948
open scoped BigOperators Matrix ENNReal
noncomputable section
set_option quotPrecheck false
variable {n:ℕ}[NeZero n]{Read:Type}
local notation "Spin" => ActualOldNativeSpinSite432 n

theorem actualOldNativeBandTransportEndpointEnvelope432(F:LiftVector→Fin 4→Fin 4→ℂ)
    (U:Config n)(cut:NativeSite n)(rm:Link n→List Read)(stride:ℕ)(a:ℝ)(ha:0≤a)
    (i j:Spin)(p:ActualOldNativeBandPath432)(c d:Fin 3):
    let A:=actualOldNativeBandTransport432 F U cut rm stride a
    A.weight i j p*‖A.coeff i j p c d‖≤
      if endSigned i.1 (actualOldNativeBandRoute432 p)=j.1 then
        actualOldNativeBandFourierMoment432 F stride a i.2 j.2 p/24 else 0:=by
  let route:=actualOldNativeBandRoute432 p
  let s:ℝ:=route.length
  by_cases h:endSigned i.1 route=j.1
  · change Real.exp (a*stride*s)*‖(if endSigned i.1 route=j.1 then
      (F p.1 i.2 j.2/24*actualOldNativeCutReadPhase432 cut (actualRouteReads i.1 route)) •
        actualOldNativeAdjointBlock432 (signedTransport U i.1 route) else 0) c d‖≤
      if endSigned i.1 route=j.1 then _ else 0
    rw [if_pos h,if_pos h]
    change Real.exp (a*stride*s)*‖(F p.1 i.2 j.2/24*actualOldNativeCutReadPhase432 cut
      (actualRouteReads i.1 route))*actualOldNativeAdjointBlock432 (signedTransport U i.1 route) c d‖≤_
    rw [norm_mul,norm_mul,norm_div,actualOldNativeCutReadPhaseNorm432,mul_one,
      show ‖(24:ℂ)‖=(24:ℝ) by norm_num]
    have he:=actualOldNativeCorrectorAdjointEntry432 (signedTransport U i.1 route) c d
    have hs:0≤s:=by dsimp [s];positivity
    have hlen:1≤(1+s)^2:=by nlinarith
    have hexp:Real.exp (a*stride*s)≤Real.exp (2*a*stride*s):=by
      apply Real.exp_le_exp.mpr
      have h0:0≤a*(stride:ℝ)*s:=mul_nonneg (mul_nonneg ha (by positivity)) hs
      linarith
    unfold actualOldNativeBandFourierMoment432
    change _≤‖F p.1 i.2 j.2‖*(1+s)^2*Real.exp (2*a*stride*s)/24
    calc
      _≤Real.exp (a*stride*s)*(‖F p.1 i.2 j.2‖/24*1):=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he (by positivity)) (Real.exp_nonneg _)
      _≤Real.exp (2*a*stride*s)*(‖F p.1 i.2 j.2‖/24*(1+s)^2):=
        mul_le_mul hexp (mul_le_mul_of_nonneg_left hlen (by positivity)) (by positivity) (Real.exp_nonneg _)
      _=_:=by ring
  · change Real.exp _*‖(if endSigned i.1 route=j.1 then _ else (0:ActualColorBlock)) c d‖≤
        if endSigned i.1 route=j.1 then _ else 0
    rw [if_neg h,if_neg h]
    simp

theorem actualOldNativeBandTransportPathRow432(F:LiftVector→Fin 4→Fin 4→ℂ)
    (U:Config n)(cut:NativeSite n)(rm:Link n→List Read)(stride:ℕ)(a:ℝ)(ha:0≤a)
    (i:Spin)(p:ActualOldNativeBandPath432)(c:Fin 3):
    let A:=actualOldNativeBandTransport432 F U cut rm stride a
    ∑j:Spin,∑d:Fin 3,A.weight i j p*‖A.coeff i j p c d‖ ≤
      (3/24:ℝ)*actualOldNativeBandAllSpinMoment432 F stride a p:=by
  classical
  dsimp only
  let x:=endSigned i.1 (actualOldNativeBandRoute432 p)
  calc
    _ ≤ ∑j:Spin,∑d:Fin 3,(if x=j.1 then
      actualOldNativeBandFourierMoment432 F stride a i.2 j.2 p/24 else 0) := by
      apply Finset.sum_le_sum
      intro j _
      apply Finset.sum_le_sum
      intro d _
      exact actualOldNativeBandTransportEndpointEnvelope432 F U cut rm stride a ha i j p c d
    _ = (3/24:ℝ)*∑t:Fin 4,actualOldNativeBandFourierMoment432 F stride a i.2 t p:=by
      rw [Fintype.sum_prod_type]
      simp only [Finset.sum_const,nsmul_eq_mul]
      rw [Finset.sum_eq_single x]
      · simp only [if_true,Finset.card_univ,Fintype.card_fin,Nat.cast_ofNat]
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro t _
        ring
      · intro z _ hz;simp [Ne.symm hz]
      · simp
    _ ≤ _:=by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      unfold actualOldNativeBandAllSpinMoment432
      exact Finset.single_le_sum (fun s (_:s∈(Finset.univ:Finset (Fin 4)))=>
        Finset.sum_nonneg (fun t _=>actualOldNativeBandMomentNonneg432 F stride a p s t)) (Finset.mem_univ i.2)

theorem actualOldNativeBandTransportPathCol432(F:LiftVector→Fin 4→Fin 4→ℂ)
    (U:Config n)(cut:NativeSite n)(rm:Link n→List Read)(stride:ℕ)(a:ℝ)(ha:0≤a)
    (j:Spin)(p:ActualOldNativeBandPath432)(d:Fin 3):
    let A:=actualOldNativeBandTransport432 F U cut rm stride a
    ∑i:Spin,∑c:Fin 3,A.weight i j p*‖A.coeff i j p c d‖ ≤
      (3/24:ℝ)*actualOldNativeBandAllSpinMoment432 F stride a p:=by
  classical
  dsimp only
  let f:=fun x:Site n=>endSigned x (actualOldNativeBandRoute432 p)
  have hf:Function.Injective f:=actualOldNativeBandEndInjective432 _
  calc
    _ ≤ ∑i:Spin,∑c:Fin 3,(if f i.1=j.1 then
      actualOldNativeBandFourierMoment432 F stride a i.2 j.2 p/24 else 0) := by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro c _
      exact actualOldNativeBandTransportEndpointEnvelope432 F U cut rm stride a ha i j p c d
    _ ≤ (3/24:ℝ)*∑s:Fin 4,actualOldNativeBandFourierMoment432 F stride a s j.2 p:=by
      rw [Fintype.sum_prod_type]
      simp only [Finset.sum_const,nsmul_eq_mul]
      by_cases h:∃x:Site n,f x=j.1
      · obtain ⟨x,hx⟩:=h
        rw [Finset.sum_eq_single x]
        · simp only [hx,if_true,Finset.card_univ,Fintype.card_fin,Nat.cast_ofNat]
          rw [Finset.mul_sum]
          apply Finset.sum_le_sum
          intro s _
          apply le_of_eq
          ring
        · intro z _ hz
          have hn:f z≠j.1:=fun he=>hz (hf (he.trans hx.symm))
          simp [hn]
        · simp
      · have he:∀x:Site n,f x≠j.1:=fun x hx=>h ⟨x,hx⟩
        simp [he]
        exact Finset.sum_nonneg (fun s _=>actualOldNativeBandMomentNonneg432 F stride a p s j.2)
    _≤_:=by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      unfold actualOldNativeBandAllSpinMoment432
      apply Finset.sum_le_sum
      intro s _
      exact Finset.single_le_sum (fun t (_:t∈(Finset.univ:Finset (Fin 4)))=>
        actualOldNativeBandMomentNonneg432 F stride a p s t) (Finset.mem_univ j.2)
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeBandTransportPathRow432
#print axioms Step17Source.Occupied.Marked.actualOldNativeBandTransportPathCol432
