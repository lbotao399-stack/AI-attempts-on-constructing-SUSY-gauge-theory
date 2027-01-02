import ActualOldOrdinaryProjectionUniformStrip432
import ActualOldOrdinaryBareBandProjection432
import ActualOldOrdinaryProjectionAnalyticFromCone432
import ActualOldOrdinaryProjectionEntryCap432
import ActualOldOrdinaryPrincipalWilsonUniform432
import ActualOldOrdinaryWilsonSqrtSlitFromCone432
/-! Literal empty incoming history, regular bare Wilson projection
on a fixed strip, including p=0. No coarse graph inverse at the
principal pole. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open Matrix Complex
open scoped BigOperators
set_option maxHeartbeats 1500000
theorem actualOldOrdinaryBareProjectionUniformStrip432:
  ∃η B:ℝ,0<η ∧ 0<B ∧ ∀i j:Fin 4,
    DifferentiableOn ℂ (fun p=>actualOldOrdinaryVariableSpinProjectionLiteral432 [] p i j)
      (actualHistoryComplexBox432 η) ∧
    ∀p∈actualHistoryComplexBox432 η,‖actualOldOrdinaryVariableSpinProjectionLiteral432 [] p i j‖≤B:=by
  let η:=min (Real.pi/2) (min (1/40000:ℝ) (actualOldOrdinaryWilsonConeκ432*Real.pi/16))
  have hη:0<η:=by unfold η actualOldOrdinaryWilsonConeκ432 actualOldOrdinaryWilsonConeC432; positivity
  have hηπ:η≤Real.pi/2:=min_le_left _ _
  have hη1:4*η≤1/10000:=by have h:η≤1/40000:=(min_le_right _ _).trans (min_le_left _ _);linarith
  have hηκ:16*η≤actualOldOrdinaryWilsonConeκ432*Real.pi:=by
    have h:η≤actualOldOrdinaryWilsonConeκ432*Real.pi/16:=(min_le_right _ _).trans (min_le_right _ _)
    linarith
  refine ⟨η,(1+4*(2*7008+1+8*8))/2,hη,by norm_num,?_⟩
  intro i j
  have hBounds(p:HistMomentum)(hp:p∈actualHistoryComplexBox432 η):
      (∀k,|(p k).re|≤3*Real.pi/2) ∧ (∀k,|(p k).im|≤η) ∧ 1≤‖actualOldOrdinaryVariableSpinHden432 [] p‖:=by
    have hx(k:Fin 4):|(p k).re|≤3*Real.pi/2:=by have hh:|(p k).re|<Real.pi+η:=(hp k).1;linarith
    have hy(k:Fin 4):|(p k).im|≤η:=(hp k).2.le
    let x:=fun k:Fin 4=>(p k).re
    let y:=fun k:Fin 4=>(p k).im
    have hX:actualOldOrdinaryWilsonL1Real432 x≤24:=by
      unfold actualOldOrdinaryWilsonL1Real432
      calc
        _≤∑k:Fin 4,3*Real.pi/2:=Finset.sum_le_sum (fun k _=>hx k)
        _≤_:=by simp [nsmul_eq_mul];linarith [Real.pi_lt_four]
    have hY:actualOldOrdinaryWilsonL1Real432 y≤1/10000:=by
      unfold actualOldOrdinaryWilsonL1Real432
      exact (Finset.sum_le_sum (fun k _=>hy k)).trans (by simpa [nsmul_eq_mul] using hη1)
    have hZ:=actualOldOrdinaryWilsonZRightHalf432 x y hX hY
    have he:(fun k=> (x k:ℂ)+(y k:ℂ)*I)=p:=by funext k;exact Complex.re_add_im (p k)
    rw [he] at hZ
    have hΩ:actualOldOrdinaryBandOmegaLiteral432 p^2=actualOldOrdinaryWilsonZLiteral432 p:=by
      change (actualOldOrdinaryWilsonZLiteral432 p).sqrt^2=actualOldOrdinaryWilsonZLiteral432 p
      exact actualOldOrdinaryComplexSqrtSquare432 _
    have hz:1/2<‖actualOldOrdinaryBandOmegaLiteral432 p‖^2:=by
      rw [←norm_pow,hΩ]
      exact hZ.trans_le (Complex.re_le_norm _)
    rw [(actualOldOrdinaryBareHdenNum432 p).1,norm_mul]
    norm_num
    exact ⟨hx,hy,by nlinarith [norm_nonneg (actualOldOrdinaryBandOmegaLiteral432 p)]⟩
  constructor
  · intro p hp
    obtain ⟨hx,hy,hH⟩:=hBounds p hp
    exact (actualOldOrdinaryProjectionCoordinatesAnalytic432 [] (by decide) p η hη.le hη1 hηκ hx hy
      (norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) hH)) i j).differentiableWithinAt
  · intro p hp
    obtain ⟨hx,hy,hH⟩:=hBounds p hp
    obtain ⟨hD,hd,_⟩:=actualOldOrdinaryPrincipalWilsonUniform432 [] p
      (fun k=>(hx k).trans (by linarith [Real.pi_lt_d2])) (fun k=>(hy k).trans (by linarith))
    have hF:‖actualOldOrdinarySpinPrincipalDLiteral432 [] p/actualOldOrdinaryVariableSpinHden432 [] p‖≤7008:=by
      rw [norm_div];exact (div_le_iff₀ (lt_of_lt_of_le (by norm_num) hH)).2 (by nlinarith)
    have hw(k:Fin 4):‖actualOldOrdinaryVariableSpinNum432 [] p k/actualOldOrdinaryVariableSpinHden432 [] p‖≤8:=by
      have hh:=hd k
      rw [(actualOldOrdinaryBarePrincipal432 p).2.2.2.1] at hh
      rw [(actualOldOrdinaryBareHdenNum432 p).2,norm_div]
      exact (div_le_iff₀ (lt_of_lt_of_le (by norm_num) hH)).2 (by nlinarith)
    exact actualOldOrdinaryPaperProjectionEntryCap432 _ _ 7008 8 hF hw i j
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldOrdinaryBareProjectionUniformStrip432
