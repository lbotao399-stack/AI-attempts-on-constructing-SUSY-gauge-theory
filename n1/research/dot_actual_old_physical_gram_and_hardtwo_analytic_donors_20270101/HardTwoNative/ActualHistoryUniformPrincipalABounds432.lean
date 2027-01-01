import ActualHistoryUniformPrincipalBounds432

/-! Actual principal a retains both literal cumulative line
factors, the true hard initial a_h and one P^-2. Uniform
bounds have no dependence on earlier history. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo

theorem actualHistCumulativeAFormula432 (steps:List ActualOrdinaryHistoryStep)(p:HistMomentum)(i:Fin 4):
    let C:=actualHistCumulative432 steps
    let k:=histScale C.width p
    (actualDiagonalHistory steps).a p i=
      actualHistCumulativeFilter432 C k i*actualHistCumulativeFilter432 C (-k) i*
        actualHardTwoPoleSplit.a k i/(C.width:ℂ)^2:=by
  let C:=actualHistCumulative432 steps
  have hn:histScale C.width (-p)= -histScale C.width p:=by funext j; simp [histScale]; ring
  change _=_
  rw [(actualDiagonalHistoryCumulativePrincipal432 steps).a p i]
  rw [hn]
  unfold actualHistCumulativeFilter432
  ring

theorem actualDiagonalHistoryUniformAUpper432 (J:ℕ)(steps:List ActualOrdinaryHistoryStep)
    (hA:ActualHistUniformAdmission432 J steps)
    (p:HistMomentum)(hp:ActualHistoryNumericalCube432 p)(i:Fin 4):
    ‖(actualDiagonalHistory steps).a p i‖≤actualHistUniformAUpper432 J:=by
  by_cases h0:steps=[]
  · subst steps
    exact (actualHardTwoPrincipalAUpper432 p (fun j=>(hp j).2) i).trans (le_max_left _ _)
  · obtain ⟨⟨r,hRJ,hEq,hR,hOdd,hM⟩⟩:=actualHistUniformRosterReceiptFromHistory432 J steps hA h0
    have hF:=actualHistRosterAliasProductUpper432 r hR hOdd hM p
      (histPrincipalAlias r.width hR.1) i (actualHistoryNumericalCubeWide432 p hp) (fun j=>(hp j).2)
    simp only [histAliasPrincipalMomentum,actualHistAliasWeightPrincipal432,one_pow,mul_one] at hF
    have hk:=actualHistScaleNumericalCube432 r.width hOdd p hp
    have hHard:=actualHardTwoPrincipalAUpper432 _ (fun j=>(hk j).2) i
    have he:=actualHistCumulativeAFormula432 steps p i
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

theorem actualDiagonalHistoryUniformARealLower432 (J:ℕ)(steps:List ActualOrdinaryHistoryStep)
    (hA:ActualHistUniformAdmission432 J steps)
    (p:HistMomentum)(hp:ActualHistoryNumericalCube432 p)(hr:∀j,(p j).im=0)(i:Fin 4):
    actualHistUniformALower432 J≤‖(actualDiagonalHistory steps).a p i‖:=by
  by_cases h0:steps=[]
  · subst steps
    exact (min_le_left _ _).trans (actualHardBasePrincipalARealLower432 p hp hr i)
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
    have hHard:c^2≤‖actualHardTwoPoleSplit.a k i‖:=
      actualHardBasePrincipalARealLower432 k hk (by intro j; simp [k,histScale,Complex.div_natCast_im,hr]) i
    have he:=actualHistCumulativeAFormula432 steps p i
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
#print axioms Step17Source.Occupied.HardTwo.actualDiagonalHistoryUniformAUpper432
#print axioms Step17Source.Occupied.HardTwo.actualDiagonalHistoryUniformARealLower432
