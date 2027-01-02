import ActualOldNativeBandErrorCompleteRows432
import ActualOldNativeBandErrorEnvelopeFactor432
namespace Step17Source.Occupied.Marked
open XuGap.ActualNativeCanonicalLiftPath851
open scoped BigOperators ENNReal
noncomputable section
set_option quotPrecheck false

def actualOldNativeBandAllSpinMoment432(F:LiftVector→Fin 4→Fin 4→ℂ)
    (stride:ℕ)(a:ℝ)(p:ActualOldNativeBandPath432):ℝ:=
  ∑s:Fin 4,∑t:Fin 4,actualOldNativeBandFourierMoment432 F stride a s t p

theorem actualOldNativeBandMomentNonneg432(F:LiftVector→Fin 4→Fin 4→ℂ)
    (stride:ℕ)(a:ℝ)(p:ActualOldNativeBandPath432)(s t:Fin 4):
    0≤actualOldNativeBandFourierMoment432 F stride a s t p:=by
  unfold actualOldNativeBandFourierMoment432
  positivity

theorem actualOldNativeBandMomentLeAll432(F:LiftVector→Fin 4→Fin 4→ℂ)
    (stride:ℕ)(a:ℝ)(p:ActualOldNativeBandPath432)(s t:Fin 4):
    actualOldNativeBandFourierMoment432 F stride a s t p≤actualOldNativeBandAllSpinMoment432 F stride a p:=by
  unfold actualOldNativeBandAllSpinMoment432
  calc
    _ ≤ ∑j:Fin 4,actualOldNativeBandFourierMoment432 F stride a s j p:=
      Finset.single_le_sum (fun j (_:j∈(Finset.univ:Finset (Fin 4)))=>
        actualOldNativeBandMomentNonneg432 F stride a p s j) (Finset.mem_univ t)
    _ ≤ _:=Finset.single_le_sum
      (fun i (_:i∈(Finset.univ:Finset (Fin 4)))=>
        Finset.sum_nonneg (fun j _=>actualOldNativeBandMomentNonneg432 F stride a p i j)) (Finset.mem_univ s)

theorem actualOldNativeBandEnvelopeAllSpin432(F:LiftVector→Fin 4→Fin 4→ℂ)
    (K:ℝ)(stride:ℕ)(a:ℝ)(s t:Fin 4)(p:ActualOldNativeTwoBandPaths432×Fin 4)
    (hK:0<K)(ha:0≤a):
    actualOldNativeBandErrorEnvelope432 F 1 K stride a s t p≤
      (2*K/(24:ℝ)^2)*actualOldNativeBandAllSpinMoment432 F stride a p.1.1*
        actualOldNativeBandAllSpinMoment432 F stride a p.1.2:=by
  apply (actualOldNativeBandErrorEnvelopeFactor432 F K stride a s t p hK ha).trans
  have h0:0≤actualOldNativeBandAllSpinMoment432 F stride a p.1.1:=
    (actualOldNativeBandMomentNonneg432 F stride a p.1.1 s p.2).trans
      (actualOldNativeBandMomentLeAll432 F stride a p.1.1 s p.2)
  exact mul_le_mul
    (mul_le_mul_of_nonneg_left (actualOldNativeBandMomentLeAll432 F stride a p.1.1 s p.2) (by positivity))
    (actualOldNativeBandMomentLeAll432 F stride a p.1.2 p.2 t)
    (actualOldNativeBandMomentNonneg432 F stride a p.1.2 p.2 t) (mul_nonneg (by positivity) h0)

theorem actualOldNativeBandFourierBudgetProduct432(F:LiftVector→Fin 4→Fin 4→ℂ)
    (K:ℝ)(stride:ℕ)(a:ℝ)(hK:0<K)(ha:0≤a):
    let M:=fun p:ActualOldNativeBandPath432=>ENNReal.ofReal (actualOldNativeBandAllSpinMoment432 F stride a p)
    let B:=ENNReal.ofReal (48*(2*K/(24:ℝ)^2))*(∑'p,M p)^2
    (∀s,actualOldNativeBandErrorFourierRowBudget432 F K stride a s≤B)∧
    (∀t,actualOldNativeBandErrorFourierColBudget432 F K stride a t≤B):=by
  let M:=fun p:ActualOldNativeBandPath432=>ENNReal.ofReal (actualOldNativeBandAllSpinMoment432 F stride a p)
  let c:=2*K/(24:ℝ)^2
  have hc:0≤c:=by dsimp [c];positivity
  have hm(p:ActualOldNativeBandPath432):0≤actualOldNativeBandAllSpinMoment432 F stride a p:=by
    unfold actualOldNativeBandAllSpinMoment432
    exact Finset.sum_nonneg (fun s _=>Finset.sum_nonneg (fun t _=>actualOldNativeBandMomentNonneg432 F stride a p s t))
  have hb: (∑'p:ActualOldNativeTwoBandPaths432×Fin 4,
      ENNReal.ofReal (12*c)*M p.1.1*M p.1.2)=ENNReal.ofReal (48*c)*(∑'p,M p)^2:=by
    rw [ENNReal.tsum_prod']
    simp only [tsum_fintype,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    have hc48:(4:ℝ≥0∞)*ENNReal.ofReal (12*c)=ENNReal.ofReal (48*c):=by
      rw [←ENNReal.ofReal_ofNat 4,←ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤4)]
      congr 1
      ring
    calc
      _ = ∑'p:ActualOldNativeTwoBandPaths432,ENNReal.ofReal (48*c)*M p.1*M p.2 := by
        apply tsum_congr
        intro p
        change (4:ℝ≥0∞)*(ENNReal.ofReal (12*c)*M p.1*M p.2)=_
        rw [←mul_assoc,←mul_assoc,hc48]
      _ = _ := by
        rw [ENNReal.tsum_prod']
        simp only [mul_assoc,ENNReal.tsum_mul_left,ENNReal.tsum_mul_right,pow_two]
        <;> ring
  change (∀s,actualOldNativeBandErrorFourierRowBudget432 F K stride a s≤
    ENNReal.ofReal (48*c)*(∑'p,M p)^2)∧
    (∀t,actualOldNativeBandErrorFourierColBudget432 F K stride a t≤
    ENNReal.ofReal (48*c)*(∑'p,M p)^2)
  constructor
  · intro s
    rw [←hb]
    unfold actualOldNativeBandErrorFourierRowBudget432
    apply ENNReal.tsum_le_tsum
    intro p
    have hp:3*(∑t:Fin 4,actualOldNativeBandErrorEnvelope432 F 1 K stride a s t p)≤
      12*c*(actualOldNativeBandAllSpinMoment432 F stride a p.1.1)*(actualOldNativeBandAllSpinMoment432 F stride a p.1.2):=by
      calc
        _ ≤ 3*(∑t:Fin 4,c*(actualOldNativeBandAllSpinMoment432 F stride a p.1.1)*
          (actualOldNativeBandAllSpinMoment432 F stride a p.1.2)) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun t _=>actualOldNativeBandEnvelopeAllSpin432 F K stride a s t p hK ha)) (by norm_num)
        _ = _:=by simp;ring
    exact (ENNReal.ofReal_le_ofReal hp).trans (by rw [ENNReal.ofReal_mul (mul_nonneg (mul_nonneg (by norm_num) hc) (hm _)),
      ENNReal.ofReal_mul (mul_nonneg (by norm_num) hc)])
  · intro t
    rw [←hb]
    unfold actualOldNativeBandErrorFourierColBudget432
    apply ENNReal.tsum_le_tsum
    intro p
    have hp:3*(∑s:Fin 4,actualOldNativeBandErrorEnvelope432 F 1 K stride a s t p)≤
      12*c*(actualOldNativeBandAllSpinMoment432 F stride a p.1.1)*(actualOldNativeBandAllSpinMoment432 F stride a p.1.2):=by
      calc
        _ ≤ 3*(∑s:Fin 4,c*(actualOldNativeBandAllSpinMoment432 F stride a p.1.1)*
          (actualOldNativeBandAllSpinMoment432 F stride a p.1.2)) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun s _=>actualOldNativeBandEnvelopeAllSpin432 F K stride a s t p hK ha)) (by norm_num)
        _ = _:=by simp;ring
    exact (ENNReal.ofReal_le_ofReal hp).trans (by rw [ENNReal.ofReal_mul (mul_nonneg (mul_nonneg (by norm_num) hc) (hm _)),
      ENNReal.ofReal_mul (mul_nonneg (by norm_num) hc)])
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeBandFourierBudgetProduct432
