import ActualOrdinaryBareCumulativeRemainderBound432
import ActualHistoryUniformPrincipalABounds432

/-! Actual bare ordinary cumulative principal s,b,a. The true
initial a=b=1 and s=Δ; use the same admitted finite filter roster.
The harmless complex s cap now uses exp(10), not the tighter
hard2-scaled exp(6). -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open scoped BigOperators

theorem actualBarePrincipalLineSqLeOne432:actualHistPrincipalLineLowerConst432^2≤1:=by
  unfold actualHistPrincipalLineLowerConst432
  have h:0≤(2:ℝ)/(3*Real.pi):=by positivity
  have h':(2:ℝ)/(3*Real.pi)≤1:=(div_le_iff₀ (by positivity)).mpr (by linarith [Real.pi_gt_three])
  nlinarith [mul_nonneg (sub_nonneg.mpr h') (add_nonneg h (by norm_num:0≤(1:ℝ)))]

theorem actualOrdinaryBareUniformBUpper432 (J:ℕ)(steps:List ActualOrdinaryHistoryStep)
    (hA:ActualHistUniformAdmission432 J steps)
    (p:HistMomentum)(hp:ActualHistoryNumericalCube432 p):
    ‖(actualOrdinaryBareDiagonalHistory432 steps).b p‖≤actualHistUniformBUpper432 J:=by
  by_cases h0:steps=[]
  · subst steps
    simp [actualOrdinaryBareDiagonalHistory432,actualOrdinaryBarePoleSplit432,actualHistUniformBUpper432]
  · obtain ⟨⟨r,hRJ,hEq,hR,hOdd,hM⟩⟩:=actualHistUniformRosterReceiptFromHistory432 J steps hA h0
    have hB:=(actualOrdinaryBareCumulativePrincipal432 steps).b p
    rw [hEq] at hB
    simp only [actualHistRosterAsCumulative432,actualOrdinaryBarePoleSplit432,mul_one] at hB
    rw [hB]
    exact (by simpa [hRJ] using actualHistRosterPrincipalBUpper432 r hR hM p hp).trans (le_max_right _ _)

theorem actualOrdinaryBareUniformBRealLower432 (J:ℕ)(steps:List ActualOrdinaryHistoryStep)
    (hA:ActualHistUniformAdmission432 J steps)
    (p:HistMomentum)(hp:ActualHistoryNumericalCube432 p)(hr:∀i,(p i).im=0):
    actualHistUniformBLower432 J≤‖(actualOrdinaryBareDiagonalHistory432 steps).b p‖:=by
  by_cases h0:steps=[]
  · subst steps
    exact (min_le_left _ _).trans (by simp [actualOrdinaryBareDiagonalHistory432,actualOrdinaryBarePoleSplit432])
  · obtain ⟨⟨r,hRJ,hEq,hR,hOdd,hM⟩⟩:=actualHistUniformRosterReceiptFromHistory432 J steps hA h0
    have hB:=(actualOrdinaryBareCumulativePrincipal432 steps).b p
    rw [hEq] at hB
    simp only [actualHistRosterAsCumulative432,actualOrdinaryBarePoleSplit432,mul_one] at hB
    rw [hB]
    exact (min_le_right _ _).trans (by simpa [hRJ] using
      actualHistPrincipalCumulativeBoxLower432 r hR hM p hr (actualHistoryNumericalCubeWide432 p hp))

theorem actualBareCumulativeAFormula432 (steps:List ActualOrdinaryHistoryStep)(p:HistMomentum)(i:Fin 4):
    let C:=actualHistCumulative432 steps
    let k:=histScale C.width p
    (actualOrdinaryBareDiagonalHistory432 steps).a p i=
      actualHistCumulativeFilter432 C k i*actualHistCumulativeFilter432 C (-k) i*
        actualOrdinaryBarePoleSplit432.a k i/(C.width:ℂ)^2:=by
  let C:=actualHistCumulative432 steps
  have hn:histScale C.width (-p)= -histScale C.width p:=by funext j; simp [histScale]
  change _=_
  rw [(actualOrdinaryBareCumulativePrincipal432 steps).a p i]
  rw [hn]
  unfold actualHistCumulativeFilter432
  ring

theorem actualOrdinaryBareUniformAUpper432 (J:ℕ)(steps:List ActualOrdinaryHistoryStep)
    (hA:ActualHistUniformAdmission432 J steps)
    (p:HistMomentum)(hp:ActualHistoryNumericalCube432 p)(i:Fin 4):
    ‖(actualOrdinaryBareDiagonalHistory432 steps).a p i‖≤actualHistUniformAUpper432 J:=by
  by_cases h0:steps=[]
  · subst steps
    have h:‖actualOrdinaryBarePoleSplit432.a p i‖≤Real.exp (1/50):=by
      simp [actualOrdinaryBarePoleSplit432]; exact Real.one_le_exp (by positivity)
    exact h.trans (le_max_left _ _)
  · obtain ⟨⟨r,hRJ,hEq,hR,hOdd,hM⟩⟩:=actualHistUniformRosterReceiptFromHistory432 J steps hA h0
    have hF:=actualHistRosterAliasProductUpper432 r hR hOdd hM p
      (histPrincipalAlias r.width hR.1) i (actualHistoryNumericalCubeWide432 p hp) (fun j=>(hp j).2)
    simp only [histAliasPrincipalMomentum,actualHistAliasWeightPrincipal432,one_pow,mul_one] at hF
    have hk:=actualHistScaleNumericalCube432 r.width hOdd p hp
    have hHard:‖actualOrdinaryBarePoleSplit432.a (histScale r.width p) i‖≤Real.exp (1/50):=by
      simp [actualOrdinaryBarePoleSplit432]; exact Real.one_le_exp (by positivity)
    have he:=actualBareCumulativeAFormula432 steps p i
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

theorem actualOrdinaryBareUniformARealLower432 (J:ℕ)(steps:List ActualOrdinaryHistoryStep)
    (hA:ActualHistUniformAdmission432 J steps)
    (p:HistMomentum)(hp:ActualHistoryNumericalCube432 p)(hr:∀j,(p j).im=0)(i:Fin 4):
    actualHistUniformALower432 J≤‖(actualOrdinaryBareDiagonalHistory432 steps).a p i‖:=by
  by_cases h0:steps=[]
  · subst steps
    exact (min_le_left _ _).trans (by
      change actualHistPrincipalLineLowerConst432^2≤‖actualOrdinaryBarePoleSplit432.a p i‖
      simpa [actualOrdinaryBarePoleSplit432] using actualBarePrincipalLineSqLeOne432)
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
    have hneg:histScale P (-p)= -k:=by funext j; simp [histScale,k]
    have hB2:b≤‖r.value (-k)‖:=by
      rw [←hneg]
      exact (min_le_right _ _).trans (by simpa [hRJ,P] using
        actualHistPrincipalCumulativeBoxLower432 r hR hM (-p) (by intro j; simp [hr j])
          (actualHistoryNumericalCubeWide432 _ (actualHistNumericalCubeNeg432 p hp)))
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
    have hHard:c^2≤‖actualOrdinaryBarePoleSplit432.a k i‖:=by
      simpa [c,actualOrdinaryBarePoleSplit432] using actualBarePrincipalLineSqLeOne432
    have he:=actualBareCumulativeAFormula432 steps p i
    dsimp only at he
    rw [hEq] at he
    rw [he,norm_div,norm_mul,norm_mul,norm_pow,Complex.norm_natCast]
    apply (min_le_right _ _).trans
    apply (le_div_iff₀ (by positivity : 0<(P:ℝ)^2)).mpr
    calc
      _=(b*c*(P:ℝ))*(b*c*(P:ℝ))*c^2:=by unfold b c; ring
      _≤_:=mul_le_mul (mul_le_mul hF1 hF2 (by positivity) (norm_nonneg _))
        hHard (by positivity) (by positivity)

theorem actualOrdinaryBareUniformSUpper432 (steps:List ActualOrdinaryHistoryStep)
    (p:HistMomentum)(hp:ActualHistoryNumericalCube432 p):
    ‖(actualOrdinaryBareDiagonalHistory432 steps).s p‖≤100*Real.exp 10:=by
  let C:=actualHistCumulative432 steps
  let P:=C.width
  have hC:=actualOrdinaryBareCumulativePrincipal432 steps
  have hP:0<(P:ℝ):=by exact_mod_cast hC.pos
  have hP1:(1:ℝ)≤P:=by exact_mod_cast (show 1≤P from hC.pos)
  have hpn:∀i,‖p i‖≤5:=by
    intro i
    calc
      _≤|(p i).re|+|(p i).im|:=Complex.norm_le_abs_re_add_abs_im _
      _≤_:=by linarith [(hp i).1,(hp i).2,Real.pi_lt_four]
  let q:=histScale P p
  have hqn:∀i,‖q i‖≤5/(P:ℝ):=by
    intro i
    dsimp [q,histScale]
    rw [norm_div,Complex.norm_natCast]
    exact div_le_div_of_nonneg_right (hpn i) hP.le
  have hq:∀i,‖histQ q i‖≤(5/(P:ℝ))*Real.exp 5:=by
    intro i
    have hh:‖q i‖≤5:=(hqn i).trans ((div_le_iff₀ (by positivity)).mpr (by linarith))
    exact (actualHistQNormLipschitz432 q i).trans
      (mul_le_mul (hqn i) (Real.exp_le_exp.mpr hh) (Real.exp_pos _).le (by positivity))
  have hq':∀i,‖histQstar q i‖≤(5/(P:ℝ))*Real.exp 5:=by
    intro i
    have hh:‖(-q) i‖≤5:=by simp; exact (hqn i).trans ((div_le_iff₀ (by positivity)).mpr (by linarith))
    unfold histQstar
    exact (actualHistQNormLipschitz432 (-q) i).trans
      (mul_le_mul (by simpa using hqn i) (Real.exp_le_exp.mpr hh) (Real.exp_pos _).le (by positivity))
  rw [hC.s]
  change ‖(P:ℂ)^2*histDelta q‖≤_
  rw [norm_mul,norm_pow,Complex.norm_natCast]
  unfold histDelta
  calc
    _≤(P:ℝ)^2*(∑i:Fin 4,‖histQ q i*histQstar q i‖):=
      mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
    _≤(P:ℝ)^2*(∑i:Fin 4,((5/(P:ℝ))*Real.exp 5)^2):=by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Finset.sum_le_sum
      intro i _
      rw [norm_mul,pow_two]
      exact mul_le_mul (hq i) (hq' i) (norm_nonneg _) (by positivity)
    _=_:=by
      simp [nsmul_eq_mul,pow_two,←Real.exp_add]
      field_simp [hP.ne'] <;> ring

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOrdinaryBareUniformSUpper432
