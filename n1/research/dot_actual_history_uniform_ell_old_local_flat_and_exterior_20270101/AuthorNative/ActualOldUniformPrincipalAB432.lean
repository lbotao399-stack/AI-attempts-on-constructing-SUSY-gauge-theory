import ActualOldUniformPoleAnalyticCore432
import ActualHistoryUniformPrincipalABounds432
noncomputable section
namespace Step17Source.Occupied.HardTwo
open scoped BigOperators
theorem actualOldDiagonalHistoryUniformBUpper432 (J:ℕ)(steps:List ActualOrdinaryHistoryStep)
    (hA:ActualHistUniformAdmission432 J steps)
    (p:HistMomentum)(hp:ActualHistoryNumericalCube432 p):
    ‖(actualOldDiagonalHistory432 steps).b p‖≤actualHistUniformBUpper432 J:=by
  by_cases h0:steps=[]
  · subst steps
    simp [actualOldDiagonalHistory432,actualOldBarePoleSplit432,actualHistUniformBUpper432]
  · obtain ⟨⟨r,hRJ,hEq,hR,hOdd,hM⟩⟩:=actualHistUniformRosterReceiptFromHistory432 J steps hA h0
    have hB:=(actualOrdinaryBareCumulativePrincipal432 steps).b p
    rw [hEq] at hB
    simp only [actualHistRosterAsCumulative432,actualOrdinaryBarePoleSplit432,mul_one] at hB
    rw [actualOldHistorySourceEqual432,hB]
    have h:=actualHistRosterPrincipalBUpper432 r hR hM p hp
    rw [hRJ] at h
    exact h.trans (le_max_right _ _)

theorem actualOldDiagonalHistoryUniformBRealLower432 (J:ℕ)(steps:List ActualOrdinaryHistoryStep)
    (hA:ActualHistUniformAdmission432 J steps)
    (p:HistMomentum)(hp:ActualHistoryNumericalCube432 p)(hr:∀i,(p i).im=0):
    actualHistUniformBLower432 J≤‖(actualOldDiagonalHistory432 steps).b p‖:=by
  by_cases h0:steps=[]
  · subst steps
    exact (min_le_left _ _).trans (by simp [actualOldDiagonalHistory432,actualOldBarePoleSplit432])
  · obtain ⟨⟨r,hRJ,hEq,hR,hOdd,hM⟩⟩:=actualHistUniformRosterReceiptFromHistory432 J steps hA h0
    have hB:=(actualOrdinaryBareCumulativePrincipal432 steps).b p
    rw [hEq] at hB
    simp only [actualHistRosterAsCumulative432,actualOrdinaryBarePoleSplit432,mul_one] at hB
    rw [actualOldHistorySourceEqual432,hB]
    exact (min_le_right _ _).trans (by simpa [hRJ] using
      actualHistPrincipalCumulativeBoxLower432 r hR hM p hr (actualHistoryNumericalCubeWide432 p hp))

theorem actualOldBarePrincipalAUpper432 (p:HistMomentum) (hp:∀i,|(p i).im|≤1/100)(i:Fin 4):
    ‖actualOldBarePoleSplit432.a p i‖≤Real.exp (1/50):=by
  simp [actualOldBarePoleSplit432]
theorem actualOldBarePrincipalARealLower432 (p:HistMomentum)
    (hp:ActualHistoryNumericalCube432 p)(hr:∀i,(p i).im=0)(i:Fin 4):
    actualHistPrincipalLineLowerConst432^2≤‖actualOldBarePoleSplit432.a p i‖:=by
  simp [actualOldBarePoleSplit432]
  unfold actualHistPrincipalLineLowerConst432
  have h:0<(Real.pi):=Real.pi_pos
  have h2:2/(3*Real.pi)≤1:=(div_le_iff₀ (by positivity)).mpr (by linarith [Real.pi_gt_three])
  rw [abs_of_nonneg (by positivity)]
  exact h2
theorem actualOldHistCumulativeAFormula432 (steps:List ActualOrdinaryHistoryStep)(p:HistMomentum)(i:Fin 4):
    let C:=actualHistCumulative432 steps
    let k:=histScale C.width p
    (actualOldDiagonalHistory432 steps).a p i=
      actualHistCumulativeFilter432 C k i*actualHistCumulativeFilter432 C (-k) i*
        actualOldBarePoleSplit432.a k i/(C.width:ℂ)^2:=by
  let C:=actualHistCumulative432 steps
  have hn:histScale C.width (-p)= -histScale C.width p:=by funext j; simp [histScale]; ring
  change _=_
  rw [actualOldHistorySourceEqual432,(actualOrdinaryBareCumulativePrincipal432 steps).a p i]
  rw [hn]
  unfold actualHistCumulativeFilter432 actualOrdinaryBarePoleSplit432 actualOldBarePoleSplit432
  ring

theorem actualOldDiagonalHistoryUniformAUpper432 (J:ℕ)(steps:List ActualOrdinaryHistoryStep)
    (hA:ActualHistUniformAdmission432 J steps)
    (p:HistMomentum)(hp:ActualHistoryNumericalCube432 p)(i:Fin 4):
    ‖(actualOldDiagonalHistory432 steps).a p i‖≤actualHistUniformAUpper432 J:=by
  by_cases h0:steps=[]
  · subst steps
    exact (actualOldBarePrincipalAUpper432 p (fun j=>(hp j).2) i).trans (le_max_left _ _)
  · obtain ⟨⟨r,hRJ,hEq,hR,hOdd,hM⟩⟩:=actualHistUniformRosterReceiptFromHistory432 J steps hA h0
    have hF:=actualHistRosterAliasProductUpper432 r hR hOdd hM p
      (histPrincipalAlias r.width hR.1) i (actualHistoryNumericalCubeWide432 p hp) (fun j=>(hp j).2)
    simp only [histAliasPrincipalMomentum,actualHistAliasWeightPrincipal432,one_pow,mul_one] at hF
    have hk:=actualHistScaleNumericalCube432 r.width hOdd p hp
    have hHard:=actualOldBarePrincipalAUpper432 _ (fun j=>(hk j).2) i
    have he:=actualOldHistCumulativeAFormula432 steps p i
    dsimp only at he
    rw [hEq] at he
    rw [he,norm_div,norm_mul,norm_pow,Complex.norm_natCast]
    have hPr:0<(r.width:ℝ):=by exact_mod_cast hR.1
    change _≤actualHistUniformAUpper432 J
    apply (div_le_iff₀ (by positivity : 0<(r.width:ℝ)^2)).mpr
    have hF':‖actualHistCumulativeFilter432 (actualHistRosterAsCumulative432 r) (histScale r.width p) i*
          actualHistCumulativeFilter432 (actualHistRosterAsCumulative432 r) (-histScale r.width p) i‖≤
        (actualHistUniformFilterConstant432 J (1/100))^2*(r.width:ℝ)^2:=by simpa [hRJ] using hF
    calc
      _≤((actualHistUniformFilterConstant432 J (1/100))^2*(r.width:ℝ)^2)*Real.exp (1/50):=
        mul_le_mul hF' hHard (norm_nonneg _) (by positivity)
      _≤_:=by
        unfold actualHistUniformAUpper432
        exact (show ((actualHistUniformFilterConstant432 J (1/100))^2*(r.width:ℝ)^2)*Real.exp (1/50)=
          ((actualHistUniformFilterConstant432 J (1/100))^2*Real.exp (1/50))*(r.width:ℝ)^2 by ring).le.trans
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))

theorem actualOldDiagonalHistoryUniformARealLower432 (J:ℕ)(steps:List ActualOrdinaryHistoryStep)
    (hA:ActualHistUniformAdmission432 J steps)
    (p:HistMomentum)(hp:ActualHistoryNumericalCube432 p)(hr:∀j,(p j).im=0)(i:Fin 4):
    actualHistUniformALower432 J≤‖(actualOldDiagonalHistory432 steps).a p i‖:=by
  by_cases h0:steps=[]
  · subst steps
    exact (min_le_left _ _).trans (actualOldBarePrincipalARealLower432 p hp hr i)
  · obtain ⟨⟨r,hRJ,hEq,hR,hOdd,hM⟩⟩:=actualHistUniformRosterReceiptFromHistory432 J steps hA h0
    let P:=r.width
    let k:=histScale P p
    let c:=actualHistPrincipalLineLowerConst432
    let b:=actualHistUniformBLower432 J
    have hPr:0<(P:ℝ):=by exact_mod_cast hR.1
    have hc:0<c:=by unfold c actualHistPrincipalLineLowerConst432; positivity
    have hb:0<b:=actualHistUniformBLowerPositive432 J
    have hB1:b≤‖r.value k‖:=
      (min_le_right _ _).trans (by simpa [hRJ,k,P] using
        actualHistPrincipalCumulativeBoxLower432 r hR hM p hr (actualHistoryNumericalCubeWide432 p hp))
    have hneg:histScale P (-p)= -k:=by funext j; simp [histScale,k]; ring
    have hB2:b≤‖r.value (-k)‖:=by
      rw [←hneg]
      exact (min_le_right _ _).trans (by simpa [hRJ,P] using
        (actualHistPrincipalCumulativeBoxLower432 r hR hM (-p) (by intro j; simp [hr j])
          (actualHistoryNumericalCubeWide432 _ (actualHistNumericalCubeNeg432 p hp))))
    have hL1:c*(P:ℝ)≤‖histLine P k i‖:=
      (le_div_iff₀ hPr).mp (actualHistPrincipalLineRealLower432 P hR.1 p i (hr i)
        (actualHistoryNumericalCubeWide432 p hp i))
    have hL2:c*(P:ℝ)≤‖histLine P (-k) i‖:=by
      rw [←hneg]
      exact (le_div_iff₀ hPr).mp (actualHistPrincipalLineRealLower432 P hR.1 (-p) i
        (by simp [hr i]) (actualHistoryNumericalCubeWide432 _ (actualHistNumericalCubeNeg432 p hp) i))
    have hF1:b*c*(P:ℝ)≤‖actualHistCumulativeFilter432 (actualHistRosterAsCumulative432 r) k i‖:=by
      unfold actualHistCumulativeFilter432 actualHistRosterAsCumulative432
      rw [norm_mul,mul_assoc]
      exact mul_le_mul hB1 hL1 (by positivity) (norm_nonneg _)
    have hF2:b*c*(P:ℝ)≤‖actualHistCumulativeFilter432 (actualHistRosterAsCumulative432 r) (-k) i‖:=by
      unfold actualHistCumulativeFilter432 actualHistRosterAsCumulative432
      rw [norm_mul,mul_assoc]
      exact mul_le_mul hB2 hL2 (by positivity) (norm_nonneg _)
    have hk:=actualHistScaleNumericalCube432 P hOdd p hp
    have hHard:c^2≤‖actualOldBarePoleSplit432.a k i‖:=
      actualOldBarePrincipalARealLower432 k hk (by intro j; simp [k,histScale,Complex.div_natCast_im,hr]) i
    have he:=actualOldHistCumulativeAFormula432 steps p i
    dsimp only at he
    rw [hEq] at he
    rw [he,norm_div,norm_mul,norm_mul,norm_pow,Complex.norm_natCast]
    apply (min_le_right _ _).trans
    apply (le_div_iff₀ (by positivity : 0<(P:ℝ)^2)).mpr
    calc
      _=(b*c*(P:ℝ))*(b*c*(P:ℝ))*c^2:=by unfold b c; ring
      _≤_:=mul_le_mul (mul_le_mul hF1 hF2 (by positivity) (norm_nonneg _))
        hHard (by positivity) (by positivity)


end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldDiagonalHistoryUniformAUpper432
#print axioms Step17Source.Occupied.HardTwo.actualOldDiagonalHistoryUniformARealLower432
#print axioms Step17Source.Occupied.HardTwo.actualOldDiagonalHistoryUniformBUpper432
#print axioms Step17Source.Occupied.HardTwo.actualOldDiagonalHistoryUniformBRealLower432
