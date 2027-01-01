import ActualHistoryUniformHScalarRealLower432

/-! Apply the uniform physical-box shrink to literal h after
a,b,Ghat have been screened uniformly. The result has a
before-L width and actual H denominator lower, no arbitrary
matrix assumption or principal s division. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open scoped BigOperators

def actualHistUniformHScalarUpper432 (J:ℕ)(κmin:ℝ):ℝ:=
  1/(actualHistUniformPrincipalm432 J/2)^2+
    4*(Real.exp (1/100)+1)^2*actualHistUniformRemainderConst432 J κmin/
      (actualHistUniformPrincipalm432 J/2)^2

def actualHistUniformHWidth432 (J:ℕ)(κmin:ℝ):ℝ:=
  actualHistoryUniformShrinkWidth432 (actualHistUniformPrincipalWidth432 J κmin)
    (actualHistUniformHScalarUpper432 J κmin) (actualHistUniformHRealLower432 J κmin)

theorem actualHistUniformHScalarUpperNonnegative432 (J:ℕ)(κmin:ℝ)(hmin:0<κmin):
    0≤actualHistUniformHScalarUpper432 J κmin:=by
  have hR:0≤actualHistUniformRemainderConst432 J κmin:=by
    have hC:=actualHistAliasPullConstantNonnegative432 J
    unfold actualHistUniformRemainderConst432 actualHistNoisePullCap432
    positivity
  unfold actualHistUniformHScalarUpper432
  positivity

theorem actualDiagonalHistoryUniformHscalarUpper432
    (J:ℕ)(steps:List ActualOrdinaryHistoryStep)(hA:ActualHistUniformAdmission432 J steps)
    (hJ:1≤J)(κmin:ℝ)(hmin:0<κmin)(hκ:∀s∈steps,κmin≤s.κ)
    (p:HistMomentum)(hp:p∈actualHistoryComplexBox432 (actualHistUniformPrincipalWidth432 J κmin)):
    ‖actualRegularHscalar (actualDiagonalHistory steps) p‖≤actualHistUniformHScalarUpper432 J κmin:=by
  let S:=actualDiagonalHistory steps
  let m:=actualHistUniformPrincipalm432 J/2
  let Q:=Real.exp (1/100)+1
  let R:=actualHistUniformRemainderConst432 J κmin
  have hm:0<m:=div_pos (actualHistUniformPrincipalmPositive432 J) (by norm_num)
  obtain ⟨hw,hw',hPrincipal⟩:=actualDiagonalHistoryUniformPrincipalNonzero432 J steps hA hJ κmin hmin hκ
  have hpNeg:(-p)∈actualHistoryComplexBox432 (actualHistUniformPrincipalWidth432 J κmin):=by
    intro i; simpa using hp i
  have hOpen:p∈actualHistoryUniformOpenBox432:=by
    rw [←actualHistoryUniformBoxEq432]
    intro i
    exact ⟨(hp i).1.trans_le (by linarith),(hp i).2.trans_le (by linarith)⟩
  have hP:=actualHistoryUniformOpenInside432 p hOpen
  have hB:m^2≤‖S.b p*S.b (-p)‖:=by
    rw [norm_mul,pow_two]
    exact mul_le_mul (hPrincipal p hp).1 (hPrincipal (-p) hpNeg).1 hm.le (norm_nonneg _)
  have haG:∀i,m^2≤‖S.a p i*S.Ghat p i‖:=by
    intro i; rw [norm_mul,pow_two]
    exact mul_le_mul ((hPrincipal p hp).2.1 i) ((hPrincipal p hp).2.2 i) hm.le (norm_nonneg _)
  have hq:∀i,‖histQ p i‖≤Q:=fun i=>actualHistQUpper432 p i (1/100) (hP i).2
  have hq':∀i,‖histQstar p i‖≤Q:=fun i=>actualHistQUpper432 (-p) i (1/100) (by simpa using (hP i).2)
  have hR:∀i,‖S.rem p i‖≤R:=fun i=>actualDiagonalHistoryUniformRemainderBound432
    J steps hA hJ κmin hmin hκ p hOpen i
  unfold actualRegularHscalar
  change ‖1/(S.b p*S.b (-p))-
    ∑i:Fin 4,histQ p i*histQstar p i*S.rem p i/(S.a p i*S.Ghat p i)‖≤_
  calc
    _≤‖1/(S.b p*S.b (-p))‖+
      ∑i:Fin 4,‖histQ p i*histQstar p i*S.rem p i/(S.a p i*S.Ghat p i)‖:=
        (norm_sub_le _ _).trans (add_le_add_right (norm_sum_le _ _) _)
    _≤1/m^2+∑i:Fin 4,Q^2*R/m^2:=by
      apply add_le_add
      · rw [norm_div,norm_one]
        exact one_div_le_one_div_of_le (by positivity) hB
      · apply Finset.sum_le_sum
        intro i _
        rw [norm_div,norm_mul,norm_mul,pow_two]
        exact div_le_div₀ (by
          have hR0:0≤R:=(norm_nonneg (S.rem p i)).trans (hR i)
          positivity) (mul_le_mul (mul_le_mul (hq i) (hq' i) (norm_nonneg _) (by positivity))
            (hR i) (norm_nonneg _) (by positivity)) (by positivity) (haG i)
    _=_:=by unfold actualHistUniformHScalarUpper432 m Q R; simp [nsmul_eq_mul]; ring

theorem actualDiagonalHistoryUniformHscalarAnalytic432
    (J:ℕ)(steps:List ActualOrdinaryHistoryStep)(hA:ActualHistUniformAdmission432 J steps)
    (hJ:1≤J)(κmin:ℝ)(hmin:0<κmin)(hκ:∀s∈steps,κmin≤s.κ)
    (p:HistMomentum)(hp:p∈actualHistoryComplexBox432 (actualHistUniformPrincipalWidth432 J κmin)):
    AnalyticAt ℂ (actualRegularHscalar (actualDiagonalHistory steps)) p:=by
  let S:=actualDiagonalHistory steps
  let m:=actualHistUniformPrincipalm432 J/2
  have hm:0<m:=div_pos (actualHistUniformPrincipalmPositive432 J) (by norm_num)
  obtain ⟨hw,hw',hPrincipal⟩:=actualDiagonalHistoryUniformPrincipalNonzero432 J steps hA hJ κmin hmin hκ
  have hL:∀s∈steps,s.L%2=1:=fun s hs=>(actualHistAdmissionWidths432 J steps hA s hs).1
  have hpNeg:(-p)∈actualHistoryComplexBox432 (actualHistUniformPrincipalWidth432 J κmin):=by
    intro i; simpa using hp i
  have hOpen:∀q∈actualHistoryComplexBox432 (actualHistUniformPrincipalWidth432 J κmin),
      q∈actualHistoryUniformOpenBox432:=by
    intro q hq
    rw [←actualHistoryUniformBoxEq432]
    intro i
    exact ⟨(hq i).1.trans_le (by linarith),(hq i).2.trans_le (by linarith)⟩
  apply actualRegularHistoryHscalarAnalyticAt432
  · exact actualDiagonalHistoryUniformPoleAnalytic432 steps hL p (actualHistoryUniformOpenInside432 p (hOpen p hp))
  · exact actualDiagonalHistoryUniformPoleAnalytic432 steps hL (-p) (actualHistoryUniformOpenInside432 (-p) (hOpen (-p) hpNeg))
  · exact mul_ne_zero (norm_pos_iff.mp (hm.trans_le (hPrincipal p hp).1))
      (norm_pos_iff.mp (hm.trans_le (hPrincipal (-p) hpNeg).1))
  · intro i; exact norm_pos_iff.mp (hm.trans_le ((hPrincipal p hp).2.1 i))
  · intro i; exact norm_pos_iff.mp (hm.trans_le ((hPrincipal p hp).2.2 i))

theorem actualDiagonalHistoryUniformHscalarNonzero432
    (J:ℕ)(steps:List ActualOrdinaryHistoryStep)(hA:ActualHistUniformAdmission432 J steps)
    (hJ:1≤J)(κmin:ℝ)(hmin:0<κmin)(hκ:∀s∈steps,κmin≤s.κ):
    0<actualHistUniformHWidth432 J κmin ∧
    actualHistUniformHWidth432 J κmin≤actualHistUniformPrincipalWidth432 J κmin/2 ∧
    ∀p∈actualHistoryComplexBox432 (actualHistUniformHWidth432 J κmin),
      actualHistUniformHRealLower432 J κmin/2≤‖actualRegularHscalar (actualDiagonalHistory steps) p‖:=by
  obtain ⟨hw,hw',hPrincipal⟩:=actualDiagonalHistoryUniformPrincipalNonzero432 J steps hA hJ κmin hmin hκ
  exact actualHistoryUniformRealLowerAtWidth432 _ _ _ _ hw
    (actualHistUniformHScalarUpperNonnegative432 J κmin hmin)
    (actualHistUniformHRealLowerPositive432 J κmin hmin)
    (actualDiagonalHistoryUniformHscalarAnalytic432 J steps hA hJ κmin hmin hκ)
    (actualDiagonalHistoryUniformHscalarUpper432 J steps hA hJ κmin hmin hκ)
    (fun p hp hr=>actualDiagonalHistoryUniformHscalarRealLower432 J steps hA hJ κmin hmin hκ p
      (by rw [←actualHistoryUniformBoxEq432]; intro i; exact
        ⟨(hp i).1.trans_le (by linarith),(hp i).2.trans_le (by linarith)⟩) hr)

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualDiagonalHistoryUniformHscalarNonzero432
