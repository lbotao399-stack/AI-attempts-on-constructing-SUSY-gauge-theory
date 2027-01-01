import ActualHistoryUniformRemainderBound432
import ActualHistoryPrincipalCommonLower432

/-! Before-L uniform bounds on actual recursively stored
principal s,b,a. All constants depend only on current J;
hard2 fixed initial factor and harmonic normalization retained. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open scoped BigOperators

def actualHistUniformBUpper432 (J:ℕ):ℝ:=
  max 1 (Real.exp (1/25)*(Real.exp (1/25))^J)

def actualHistUniformBLower432 (J:ℕ):ℝ:=
  min 1 ((actualHistPrincipalLineLowerConst432^4)^J*Real.exp (-36))

def actualHistUniformAUpper432 (J:ℕ):ℝ:=
  max (Real.exp (1/50)) ((actualHistUniformFilterConstant432 J (1/100))^2*Real.exp (1/50))

def actualHistUniformALower432 (J:ℕ):ℝ:=
  min (actualHistPrincipalLineLowerConst432^2)
    (((actualHistUniformBLower432 J*actualHistPrincipalLineLowerConst432)^2)*
      actualHistPrincipalLineLowerConst432^2)

theorem actualHistUniformBLowerPositive432 (J:ℕ):0<actualHistUniformBLower432 J:=by
  unfold actualHistUniformBLower432 actualHistPrincipalLineLowerConst432
  positivity

theorem actualHistUniformALowerPositive432 (J:ℕ):0<actualHistUniformALower432 J:=by
  unfold actualHistUniformALower432
  have hB:=actualHistUniformBLowerPositive432 J
  unfold actualHistPrincipalLineLowerConst432
  positivity

theorem actualHistNumericalCubeNeg432 (p:HistMomentum)(hp:ActualHistoryNumericalCube432 p):
    ActualHistoryNumericalCube432 (-p):=by
  intro i
  simpa using hp i

theorem actualHistRosterPrincipalBUpper432 (r:ActualHistBoxRoster432)
    (hR:ActualHistBoxRosterWidths432 r)(hM:actualHistBoxRosterRatioMass432 r≤1)
    (p:HistMomentum)(hp:ActualHistoryNumericalCube432 p):
    ‖r.value (histScale r.width p)‖≤Real.exp (1/25)*(Real.exp (1/25))^r.J:=by
  have hCommon:‖histBox r.width (histScale r.width p)‖≤Real.exp (1/25):=by
    rw [←histAliasPrincipalMomentum r.width hR.1]
    have h:=actualHistBoxAliasProbabilityCap432 r.width r.width hR.1 hR.1 p
      (histPrincipalAlias r.width hR.1) (1/100) (by norm_num) (fun i=>(hp i).2)
    have hW:(r.width:ℝ)≠0:=by exact_mod_cast hR.1.ne'
    rw [show (4*(1/100:ℝ)*r.width/r.width)=1/25 by field_simp [hW] <;> ring] at h
    exact h
  have hExtra:‖r.extraValue (histScale r.width p)‖≤Real.exp (1/25):=by
    rw [←histAliasPrincipalMomentum r.width hR.1]
    have h:=(actualHistBoxRosterExtraAliasPrice432 r hR hM p
      (histPrincipalAlias r.width hR.1) (1/100) (by norm_num) (fun i=>(hp i).2)).1
    convert h using 2 <;> norm_num
  change ‖histBox r.width (histScale r.width p)^r.J*r.extraValue (histScale r.width p)‖≤_
  rw [norm_mul,norm_pow]
  exact (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hCommon r.J) hExtra
    (norm_nonneg _) (by positivity)).trans_eq (mul_comm _ _)

theorem actualDiagonalHistoryUniformBUpper432 (J:ℕ)(steps:List ActualOrdinaryHistoryStep)
    (hA:ActualHistUniformAdmission432 J steps)
    (p:HistMomentum)(hp:ActualHistoryNumericalCube432 p):
    ‖(actualDiagonalHistory steps).b p‖≤actualHistUniformBUpper432 J:=by
  by_cases h0:steps=[]
  · subst steps
    simp [actualDiagonalHistory,actualHardTwoPoleSplit,actualHistUniformBUpper432]
  · obtain ⟨⟨r,hRJ,hEq,hR,hOdd,hM⟩⟩:=actualHistUniformRosterReceiptFromHistory432 J steps hA h0
    have hB:=(actualDiagonalHistoryCumulativePrincipal432 steps).b p
    rw [hEq] at hB
    simp only [actualHistRosterAsCumulative432,actualHardTwoPoleSplit,mul_one] at hB
    rw [hB]
    have h:=actualHistRosterPrincipalBUpper432 r hR hM p hp
    rw [hRJ] at h
    exact h.trans (le_max_right _ _)

theorem actualDiagonalHistoryUniformBRealLower432 (J:ℕ)(steps:List ActualOrdinaryHistoryStep)
    (hA:ActualHistUniformAdmission432 J steps)
    (p:HistMomentum)(hp:ActualHistoryNumericalCube432 p)(hr:∀i,(p i).im=0):
    actualHistUniformBLower432 J≤‖(actualDiagonalHistory steps).b p‖:=by
  by_cases h0:steps=[]
  · subst steps
    exact (min_le_left _ _).trans (by simp [actualDiagonalHistory,actualHardTwoPoleSplit])
  · obtain ⟨⟨r,hRJ,hEq,hR,hOdd,hM⟩⟩:=actualHistUniformRosterReceiptFromHistory432 J steps hA h0
    have hB:=(actualDiagonalHistoryCumulativePrincipal432 steps).b p
    rw [hEq] at hB
    simp only [actualHistRosterAsCumulative432,actualHardTwoPoleSplit,mul_one] at hB
    rw [hB]
    exact (min_le_right _ _).trans (by simpa [hRJ] using
      actualHistPrincipalCumulativeBoxLower432 r hR hM p hr (actualHistoryNumericalCubeWide432 p hp))

theorem actualHardBasePrincipalARealLower432 (p:HistMomentum)
    (hp:ActualHistoryNumericalCube432 p)(hr:∀i,(p i).im=0)(i:Fin 4):
    actualHistPrincipalLineLowerConst432^2≤‖actualHardTwoPoleSplit.a p i‖:=by
  have h1:=actualHistPrincipalLineRealLower432 2 (by decide) p i (hr i)
    (actualHistoryNumericalCubeWide432 p hp i)
  have h2:=actualHistPrincipalLineRealLower432 2 (by decide) (-p) i (by simp [hr])
    (actualHistoryNumericalCubeWide432 (-p) (actualHistNumericalCubeNeg432 p hp) i)
  have hneg:histScale 2 (-p)= -histScale 2 p:=by funext j; simp [histScale]; ring
  rw [hneg] at h2
  change _≤‖histLine 2 (histScale 2 p) i*histLine 2 (-histScale 2 p) i/4‖
  rw [norm_div,norm_mul]
  norm_num
  have hL:0≤actualHistPrincipalLineLowerConst432:=by unfold actualHistPrincipalLineLowerConst432; positivity
  calc
    _≤(‖histLine 2 (histScale 2 p) i‖/2)*(‖histLine 2 (-histScale 2 p) i‖/2):=
      by
        rw [pow_two]
        exact mul_le_mul (by simpa using h1) (by simpa using h2) hL (by positivity)
    _=_:=by ring

theorem actualHistQNormLipschitz432 (p:HistMomentum)(i:Fin 4):
    ‖histQ p i‖≤‖p i‖*Real.exp ‖p i‖:=by
  unfold histQ
  simpa [norm_mul] using Complex.norm_exp_sub_sum_le_norm_mul_exp (Complex.I*p i) 1

/-- The scale-normalized denominator s=(2P)^2 Δ(p/(2P))
has one fixed numeric bound on the same complex cube. -/
theorem actualDiagonalHistoryUniformSUpper432 (steps:List ActualOrdinaryHistoryStep)
    (p:HistMomentum)(hp:ActualHistoryNumericalCube432 p):
    ‖(actualDiagonalHistory steps).s p‖≤100*Real.exp 6:=by
  let C:=actualHistCumulative432 steps
  let P:=C.width
  have hC:=actualDiagonalHistoryCumulativePrincipal432 steps
  have hP:0<(P:ℝ):=by exact_mod_cast hC.pos
  have hP1:(1:ℝ)≤P:=by exact_mod_cast (show 1≤P from hC.pos)
  have hpn:∀i,‖p i‖≤5:=by
    intro i
    calc
      _≤|(p i).re|+|(p i).im|:=Complex.norm_le_abs_re_add_abs_im _
      _≤_:=by linarith [(hp i).1,(hp i).2,Real.pi_lt_four]
  let q:=histScale 2 (histScale P p)
  have hqn:∀i,‖q i‖≤5/(2*(P:ℝ)):=by
    intro i
    dsimp [q,histScale]
    rw [norm_div,norm_div,Complex.norm_natCast]
    norm_num
    exact (div_le_div_of_nonneg_right (div_le_div_of_nonneg_right (hpn i) hP.le) (by norm_num)).trans_eq (by ring)
  have hq:∀i,‖histQ q i‖≤(5/(2*(P:ℝ)))*Real.exp 3:=by
    intro i
    have hh:‖q i‖≤3:=(hqn i).trans ((div_le_iff₀ (by positivity)).mpr (by linarith))
    exact (actualHistQNormLipschitz432 q i).trans
      (mul_le_mul (hqn i) (Real.exp_le_exp.mpr hh) (Real.exp_pos _).le (by positivity))
  have hq':∀i,‖histQstar q i‖≤(5/(2*(P:ℝ)))*Real.exp 3:=by
    intro i
    have hh:‖(-q) i‖≤3:=by simp; exact (hqn i).trans ((div_le_iff₀ (by positivity)).mpr (by linarith))
    unfold histQstar
    exact (actualHistQNormLipschitz432 (-q) i).trans
      (mul_le_mul (by simpa using hqn i) (Real.exp_le_exp.mpr hh) (Real.exp_pos _).le (by positivity))
  rw [hC.s]
  change ‖(P:ℂ)^2*(4*histDelta q)‖≤_
  rw [norm_mul,norm_pow,Complex.norm_natCast,norm_mul]
  norm_num
  unfold histDelta
  calc
    _≤(P:ℝ)^2*(4*(∑i:Fin 4,‖histQ q i*histQstar q i‖)):=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by norm_num)) (by positivity)
    _≤(P:ℝ)^2*(4*(∑i:Fin 4,((5/(2*(P:ℝ)))*Real.exp 3)^2)):=by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply Finset.sum_le_sum
      intro i _
      rw [norm_mul,pow_two]
      exact mul_le_mul (hq i) (hq' i) (norm_nonneg _) (by positivity)
    _=_:=by
      simp [nsmul_eq_mul,pow_two,←Real.exp_add]
      rw [show Real.exp 6 = Real.exp 3 * Real.exp 3 by rw [←Real.exp_add]; norm_num]
      field_simp [hP.ne'] <;> ring

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualDiagonalHistoryUniformSUpper432
#print axioms Step17Source.Occupied.HardTwo.actualDiagonalHistoryUniformBRealLower432
