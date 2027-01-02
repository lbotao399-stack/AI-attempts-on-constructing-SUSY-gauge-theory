import ActualOldNativeCoarseBandCommonEnvelopes432
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
  XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualNativeGroupedPathPrice851
  XuGap.ActualNativeSignedRootedPredictor851
open scoped BigOperators Matrix ENNReal Matrix.Norms.L2Operator
noncomputable section
local instance : NormedAlgebra ℝ Mat2 := NormedAlgebra.restrictScalars ℝ ℂ Mat2
set_option quotPrecheck false
variable {n:ℕ}[NeZero n]{Read:Type}
local notation "Spin" => ActualOldNativeSpinSite432 n
local notation "Pth" => ActualOldNativeBandPath432
local notation "E" => (Link n × Fin 3 → ℝ)
theorem actualOldNativeBandTransportCommonEnvelopeCompleteRows432(F:LiftVector→Fin 4→Fin 4→ℂ)
    (cut:NativeSite n)(Kprice:ℝ)(hP:0≤Kprice)(rm:Link n→List Read)(stride:ℕ)(a:ℝ):
    let D:=(actualOldNativeBandTransportCommonEnvelope432 F cut Kprice hP rm stride a).bank
    let M:=fun p:Pth=>ENNReal.ofReal (actualOldNativeBandAllSpinMoment432 F stride a p)
    let Budget:=ENNReal.ofReal (3*Kprice/24)*(∑'p,M p)
    (∀i:Spin,∀c:Fin 3,
      (∑'p:Pth,ENNReal.ofReal (∑j:Spin,∑d:Fin 3,D.weight i j p*‖D.coeff i j p c d‖))≤Budget)∧
    (∀j:Spin,∀d:Fin 3,
      (∑'p:Pth,ENNReal.ofReal (∑i:Spin,∑c:Fin 3,D.weight i j p*‖D.coeff i j p c d‖))≤Budget):=by
  classical
  let D:=(actualOldNativeBandTransportCommonEnvelope432 F cut Kprice hP rm stride a).bank
  let Q:=fun s t p=>Kprice*actualOldNativeBandFourierMoment432 F stride a s t p/24
  have hQ(s t p):0≤Q s t p:=by
    dsimp [Q]
    exact div_nonneg (mul_nonneg hP (actualOldNativeBandMomentNonneg432 F stride a p s t)) (by norm_num)
  have hEntry(i j:Spin)(p:Pth)(c d:Fin 3):
    D.weight i j p*‖D.coeff i j p c d‖ ≤ (if endSigned i.1 (actualOldNativeBandRoute432 p)=j.1 then Q i.2 j.2 p else 0) :=
    le_of_eq (actualOldNativeBandTransportCommonEnvelopeEntry432 F cut Kprice hP rm stride a i j p c d)
  have hRow(i:Spin)(c:Fin 3)(p:Pth):
      ∑j:Spin,∑d:Fin 3,D.weight i j p*‖D.coeff i j p c d‖≤
        (3*Kprice/24)*actualOldNativeBandAllSpinMoment432 F stride a p:=by
    let x:=endSigned i.1 (actualOldNativeBandRoute432 p)
    calc
      _≤∑j:Spin,∑d:Fin 3,(if x=j.1 then Q i.2 j.2 p else 0):=
        Finset.sum_le_sum (fun j _=>Finset.sum_le_sum (fun d _=>hEntry i j p c d))
      _=(3*Kprice/24)*∑t:Fin 4,actualOldNativeBandFourierMoment432 F stride a i.2 t p:=by
        rw [Fintype.sum_prod_type]
        simp only [Finset.sum_const,nsmul_eq_mul]
        rw [Finset.sum_eq_single x]
        · simp only [if_true,Finset.card_univ,Fintype.card_fin,Nat.cast_ofNat]
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro t _
          dsimp [Q];ring
        · intro z _ hz;simp [Ne.symm hz]
        · simp
      _≤_:=by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        unfold actualOldNativeBandAllSpinMoment432
        exact Finset.single_le_sum (fun s (_:s∈(Finset.univ:Finset (Fin 4)))=>
          Finset.sum_nonneg (fun t _=>actualOldNativeBandMomentNonneg432 F stride a p s t)) (Finset.mem_univ i.2)
  have hCol(j:Spin)(d:Fin 3)(p:Pth):
      ∑i:Spin,∑c:Fin 3,D.weight i j p*‖D.coeff i j p c d‖≤
        (3*Kprice/24)*actualOldNativeBandAllSpinMoment432 F stride a p:=by
    let f:=fun x:Site n=>endSigned x (actualOldNativeBandRoute432 p)
    have hf:Function.Injective f:=actualOldNativeBandEndInjective432 _
    calc
      _≤∑i:Spin,∑c:Fin 3,(if f i.1=j.1 then Q i.2 j.2 p else 0):=
        Finset.sum_le_sum (fun i _=>Finset.sum_le_sum (fun c _=>hEntry i j p c d))
      _≤(3*Kprice/24)*∑s:Fin 4,actualOldNativeBandFourierMoment432 F stride a s j.2 p:=by
        rw [Fintype.sum_prod_type]
        simp only [Finset.sum_const,nsmul_eq_mul]
        by_cases hh:∃x:Site n,f x=j.1
        · obtain ⟨x,hx⟩:=hh
          rw [Finset.sum_eq_single x]
          · simp only [hx,if_true,Finset.card_univ,Fintype.card_fin,Nat.cast_ofNat]
            rw [Finset.mul_sum]
            apply Finset.sum_le_sum
            intro s _
            apply le_of_eq
            dsimp [Q];ring
          · intro z _ hz
            have hn:f z≠j.1:=fun he=>hz (hf (he.trans hx.symm))
            simp [hn]
          · simp
        · have he:∀x:Site n,f x≠j.1:=fun x hx=>hh ⟨x,hx⟩
          simp [he]
          exact mul_nonneg (by positivity) (Finset.sum_nonneg (fun s _=>actualOldNativeBandMomentNonneg432 F stride a p s j.2))
      _≤_:=by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        unfold actualOldNativeBandAllSpinMoment432
        exact Finset.sum_le_sum (fun s _=>Finset.single_le_sum
          (fun t (_:t∈(Finset.univ:Finset (Fin 4)))=>actualOldNativeBandMomentNonneg432 F stride a p s t) (Finset.mem_univ j.2))
  constructor
  · intro i c
    rw [←ENNReal.tsum_mul_left]
    apply ENNReal.tsum_le_tsum
    intro p
    rw [←ENNReal.ofReal_mul (show 0≤3*Kprice/24 by positivity)]
    exact ENNReal.ofReal_le_ofReal (hRow i c p)
  · intro j d
    rw [←ENNReal.tsum_mul_left]
    apply ENNReal.tsum_le_tsum
    intro p
    rw [←ENNReal.ofReal_mul (show 0≤3*Kprice/24 by positivity)]
    exact ENNReal.ofReal_le_ofReal (hCol j d p)
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeBandTransportCommonEnvelopeCompleteRows432
