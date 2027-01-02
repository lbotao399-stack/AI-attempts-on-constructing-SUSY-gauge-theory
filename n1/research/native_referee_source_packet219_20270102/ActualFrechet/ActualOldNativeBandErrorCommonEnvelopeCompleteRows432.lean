import ActualOldNativeCoarseBandCommonEnvelopes432
import ActualOldNativeBandFourierBudgetProduct432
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
local notation "Pth" => ActualOldNativeTwoBandPaths432×Fin 4
local notation "E" => (Link n × Fin 3 → ℝ)
theorem actualOldNativeBandErrorCommonEnvelopeCompleteRows432(F:LiftVector→Fin 4→Fin 4→ℂ)
    (cut:NativeSite n)(η K ηprice Kprice:ℝ)(hη:0<ηprice)(hK:0<Kprice)
    (rm:Link n→List Read)(stride:ℕ)(a:ℝ)(ha:0≤a):
    let D:=(actualOldNativeBandErrorCommonEnvelope432 F cut η K ηprice Kprice hη hK rm stride a).bank
    let M:=fun p:ActualOldNativeBandPath432=>ENNReal.ofReal (actualOldNativeBandAllSpinMoment432 F stride a p)
    let Budget:=ENNReal.ofReal ηprice*(ENNReal.ofReal (48*(2*Kprice/(24:ℝ)^2))*(∑'p,M p)^2)
    (∀i:Spin,∀c:Fin 3,
      (∑'p:Pth,ENNReal.ofReal (∑j:Spin,∑d:Fin 3,D.weight i j p*‖D.coeff i j p c d‖))≤Budget)∧
    (∀j:Spin,∀d:Fin 3,
      (∑'p:Pth,ENNReal.ofReal (∑i:Spin,∑c:Fin 3,D.weight i j p*‖D.coeff i j p c d‖))≤Budget):=by
  classical
  let D:=(actualOldNativeBandErrorCommonEnvelope432 F cut η K ηprice Kprice hη hK rm stride a).bank
  let Q:=fun s t p=>actualOldNativeBandErrorEnvelope432 F ηprice Kprice stride a s t p
  have hQ(s t p):0≤Q s t p:=actualOldNativeBandErrorEnvelopeNonneg432 F ηprice Kprice stride a s t p hη hK
  have hEntry(i j:Spin)(p:Pth)(c d:Fin 3):
    D.weight i j p*‖D.coeff i j p c d‖ ≤ (if endSigned i.1 (actualOldNativeBandJoinedRoute432 p.1)=j.1 then Q i.2 j.2 p else 0) :=
    le_of_eq (actualOldNativeBandErrorCommonEnvelopeEntry432 F cut η K ηprice Kprice hη hK rm stride a i j p c d)
  have hRow(i:Spin)(c:Fin 3)(p:Pth):
      ∑j:Spin,∑d:Fin 3,D.weight i j p*‖D.coeff i j p c d‖≤3*∑t:Fin 4,Q i.2 t p:=by
    let x:=endSigned i.1 (actualOldNativeBandJoinedRoute432 p.1)
    calc
      _≤∑j:Spin,∑d:Fin 3,(if x=j.1 then Q i.2 j.2 p else 0):=
        Finset.sum_le_sum (fun j _=>Finset.sum_le_sum (fun d _=>hEntry i j p c d))
      _=_:=by
        rw [Fintype.sum_prod_type]
        simp only [Finset.sum_const,Fintype.card_fin,nsmul_eq_mul]
        rw [Finset.sum_eq_single x]
        · simp [Finset.mul_sum]
        · intro z _ hz; simp [Ne.symm hz]
        · simp
  have hCol(j:Spin)(d:Fin 3)(p:Pth):
      ∑i:Spin,∑c:Fin 3,D.weight i j p*‖D.coeff i j p c d‖≤3*∑s:Fin 4,Q s j.2 p:=by
    let f:=fun x:Site n=>endSigned x (actualOldNativeBandJoinedRoute432 p.1)
    have hf:Function.Injective f:=actualOldNativeBandEndInjective432 _
    calc
      _≤∑i:Spin,∑c:Fin 3,(if f i.1=j.1 then Q i.2 j.2 p else 0):=
        Finset.sum_le_sum (fun i _=>Finset.sum_le_sum (fun c _=>hEntry i j p c d))
      _≤_:=by
        rw [Fintype.sum_prod_type]
        simp only [Finset.sum_const,Fintype.card_fin,nsmul_eq_mul]
        by_cases hh:∃x:Site n,f x=j.1
        · obtain ⟨x,hx⟩:=hh
          rw [Finset.sum_eq_single x]
          · simp [hx,Finset.mul_sum]
          · intro z _ hz
            have hn:f z≠j.1:=fun he=>hz (hf (he.trans hx.symm))
            simp [hn]
          · simp
        · have he:∀x:Site n,f x≠j.1:=fun x hx=>hh ⟨x,hx⟩
          simp [he]
          exact Finset.sum_nonneg (fun s _=>hQ s j.2 p)
  have hBud:=actualOldNativeBandFourierBudgetProduct432 F Kprice stride a hK ha
  constructor
  · intro i c
    have hRow':(∑'p:Pth,ENNReal.ofReal (∑j:Spin,∑d:Fin 3,D.weight i j p*‖D.coeff i j p c d‖))≤
      ENNReal.ofReal ηprice*actualOldNativeBandErrorFourierRowBudget432 F Kprice stride a i.2:=by
      unfold actualOldNativeBandErrorFourierRowBudget432
      rw [←ENNReal.tsum_mul_left]
      apply ENNReal.tsum_le_tsum
      intro p
      refine (ENNReal.ofReal_le_ofReal (hRow i c p)).trans_eq ?_
      dsimp only [Q]
      simp only [actualOldNativeBandErrorEnvelopeScale432 F ηprice Kprice stride a i.2]
      rw [←Finset.mul_sum,mul_left_comm,ENNReal.ofReal_mul hη.le]
    exact hRow'.trans (mul_le_mul_left' (hBud.1 i.2) _)
  · intro j d
    have hCol':(∑'p:Pth,ENNReal.ofReal (∑i:Spin,∑c:Fin 3,D.weight i j p*‖D.coeff i j p c d‖))≤
      ENNReal.ofReal ηprice*actualOldNativeBandErrorFourierColBudget432 F Kprice stride a j.2:=by
      unfold actualOldNativeBandErrorFourierColBudget432
      rw [←ENNReal.tsum_mul_left]
      apply ENNReal.tsum_le_tsum
      intro p
      refine (ENNReal.ofReal_le_ofReal (hCol j d p)).trans_eq ?_
      dsimp only [Q]
      simp only [actualOldNativeBandErrorEnvelopeScale432 F ηprice Kprice stride a]
      rw [←Finset.mul_sum,mul_left_comm,ENNReal.ofReal_mul hη.le]
    exact hCol'.trans (mul_le_mul_left' (hBud.2 j.2) _)
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeBandErrorCommonEnvelopeCompleteRows432
