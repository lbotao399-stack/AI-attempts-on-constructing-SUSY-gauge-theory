import ActualOldUniformRemainderBound432
import ActualOldUniformPrincipalAB432
import ActualOldUniformPrincipalS432
import ActualHistoryUniformGhatBounds432
noncomputable section
namespace Step17Source.Occupied.HardTwo
def actualOldHistUniformGhatUpper432 (J:ℕ)(κmin:ℝ):ℝ:=
  actualHistUniformAUpper432 J+100*Real.exp 10*actualOldHistUniformRemainderConst432 J κmin

theorem actualOldHistUniformGhatUpperPositive432 (J:ℕ)(κmin:ℝ)(hmin:0<κmin):
    0<actualOldHistUniformGhatUpper432 J κmin:=by
  have hA:0<actualHistUniformAUpper432 J:=(Real.exp_pos (1/50)).trans_le (le_max_left _ _)
  have hR:0≤actualOldHistUniformRemainderConst432 J κmin:=by
    unfold actualOldHistUniformRemainderConst432
    have hC:=actualHistAliasPullConstantNonnegative432 J
    unfold actualHistNoisePullCap432
    positivity
  unfold actualOldHistUniformGhatUpper432
  exact add_pos_of_pos_of_nonneg hA (by positivity)

theorem actualOldDiagonalHistoryUniformGhatUpper432 (J:ℕ)(steps:List ActualOrdinaryHistoryStep)
    (hA:ActualHistUniformAdmission432 J steps)(hJ:1≤J)
    (κmin:ℝ)(hmin:0<κmin)(hκ:∀s∈steps,κmin≤s.κ)
    (p:HistMomentum)(hp:p∈actualHistoryUniformOpenBox432)(i:Fin 4):
    ‖(actualOldDiagonalHistory432 steps).Ghat p i‖≤actualOldHistUniformGhatUpper432 J κmin:=by
  have hP:=actualHistoryUniformOpenInside432 p hp
  unfold ActualDiagonalPoleSplit.Ghat actualOldHistUniformGhatUpper432
  calc
    _≤‖(actualOldDiagonalHistory432 steps).a p i‖+
      ‖(actualOldDiagonalHistory432 steps).s p*(actualOldDiagonalHistory432 steps).rem p i‖:=norm_add_le _ _
    _≤_:=by
      rw [norm_mul]
      exact add_le_add (actualOldDiagonalHistoryUniformAUpper432 J steps hA p hP i)
        (mul_le_mul (actualOldDiagonalHistoryUniformSUpper432 steps p hP)
          (actualOldDiagonalHistoryUniformRemainderBound432 J steps hA hJ κmin hmin hκ p hp i)
          (norm_nonneg _) (by positivity))

theorem actualOldDiagonalHistoryUniformGhatRealLower432 (J:ℕ)(steps:List ActualOrdinaryHistoryStep)
    (hA:ActualHistUniformAdmission432 J steps)
    (κmin:ℝ)(hmin:0<κmin)(hκ:∀s∈steps,κmin≤s.κ)
    (p:HistMomentum)(hp:p∈actualHistoryUniformOpenBox432)(hr:∀i,(p i).im=0)(i:Fin 4):
    actualHistUniformALower432 J≤‖(actualOldDiagonalHistory432 steps).Ghat p i‖:=by
  let S:=actualOldDiagonalHistory432 steps
  have hPos:=actualOldHistoryPositiveSplit432 steps
    (fun s hs=>hmin.trans_le (hκ s hs)) p (actualHistoryUniformRealInside432 p hp hr)
  obtain ⟨a,ha,hea⟩:=hPos.a i
  obtain ⟨s,hs,hes⟩:=hPos.s
  obtain ⟨r,hr0,her⟩:=hPos.rem i
  have hAlow:=actualOldDiagonalHistoryUniformARealLower432 J steps hA p
    (actualHistoryUniformOpenInside432 p hp) hr i
  change actualHistUniformALower432 J≤‖S.a p i‖ at hAlow
  rw [hea,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ha] at hAlow
  change _≤‖S.a p i+S.s p*S.rem p i‖
  rw [hea,hes,her,←Complex.ofReal_mul,←Complex.ofReal_add,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (by positivity)]
  nlinarith [mul_nonneg hs hr0]

def actualOldHistUniformPrincipalM432 (J:ℕ)(κmin:ℝ):ℝ:=
  1+actualHistUniformAUpper432 J+actualHistUniformBUpper432 J+
    actualOldHistUniformGhatUpper432 J κmin

def actualOldHistUniformPrincipalWidth432 (J:ℕ)(κmin:ℝ):ℝ:=
  actualHistoryUniformShrinkWidth432 (1/100) (actualOldHistUniformPrincipalM432 J κmin)
    (actualHistUniformPrincipalm432 J)

theorem actualOldHistUniformPrincipalMNonnegative432 (J:ℕ)(κmin:ℝ)(hmin:0<κmin):
    0≤actualOldHistUniformPrincipalM432 J κmin:=by
  have hG:=actualOldHistUniformGhatUpperPositive432 J κmin hmin
  have hA:0≤actualHistUniformAUpper432 J:=(Real.exp_pos (1/50)).le.trans (le_max_left _ _)
  have hB:0≤actualHistUniformBUpper432 J:=(by norm_num:0≤(1:ℝ)).trans (le_max_left _ _)
  unfold actualOldHistUniformPrincipalM432
  linarith

/-- Uniform explicit width independent of the actual list of
finer widths, and literal b,a,Ghat lower there. -/
theorem actualOldDiagonalHistoryUniformPrincipalNonzero432
    (J:ℕ)(steps:List ActualOrdinaryHistoryStep)(hA:ActualHistUniformAdmission432 J steps)
    (hJ:1≤J)(κmin:ℝ)(hmin:0<κmin)(hκ:∀s∈steps,κmin≤s.κ):
    0<actualOldHistUniformPrincipalWidth432 J κmin ∧
    actualOldHistUniformPrincipalWidth432 J κmin≤1/200 ∧
    ∀p∈actualHistoryComplexBox432 (actualOldHistUniformPrincipalWidth432 J κmin),
      actualHistUniformPrincipalm432 J/2≤‖(actualOldDiagonalHistory432 steps).b p‖∧
      (∀i,actualHistUniformPrincipalm432 J/2≤‖(actualOldDiagonalHistory432 steps).a p i‖)∧
      (∀i,actualHistUniformPrincipalm432 J/2≤‖(actualOldDiagonalHistory432 steps).Ghat p i‖):=by
  let S:=actualOldDiagonalHistory432 steps
  let M:=actualOldHistUniformPrincipalM432 J κmin
  let m:=actualHistUniformPrincipalm432 J
  have hM:0≤M:=actualOldHistUniformPrincipalMNonnegative432 J κmin hmin
  have hm:0<m:=actualHistUniformPrincipalmPositive432 J
  have hL:∀s∈steps,s.L%2=1:=fun s hs=>(actualHistAdmissionWidths432 J steps hA s hs).1
  have hP:∀p∈actualHistoryComplexBox432 (1/100),ActualHistoryNumericalCube432 p:=by
    intro p hp
    exact actualHistoryUniformOpenInside432 p (actualHistoryUniformBoxEq432 ▸ hp)
  have hOpen:∀p∈actualHistoryComplexBox432 (1/100),p∈actualHistoryUniformOpenBox432:=by
    intro p hp; exact actualHistoryUniformBoxEq432 ▸ hp
  have hPole:∀p∈actualHistoryComplexBox432 (1/100),ActualHistoryPoleAnalyticAt432 S p:=
    fun p hp=>actualOldHistoryUniformPoleAnalytic432 steps hL p (hP p hp)
  have hGU:=actualOldHistUniformGhatUpperPositive432 J κmin hmin
  have hAU:0≤actualHistUniformAUpper432 J:=(Real.exp_pos (1/50)).le.trans (le_max_left _ _)
  have hBU:0≤actualHistUniformBUpper432 J:=(by norm_num:0≤(1:ℝ)).trans (le_max_left _ _)
  have hB:=actualHistoryUniformRealLowerAtWidth432 S.b (1/100) M m (by norm_num) hM hm
    (fun p hp=>(hPole p hp).b)
    (fun p hp=>(actualOldDiagonalHistoryUniformBUpper432 J steps hA p (hP p hp)).trans (by dsimp [M,actualOldHistUniformPrincipalM432]; linarith))
    (fun p hp hr=>(min_le_right _ _).trans (actualOldDiagonalHistoryUniformBRealLower432 J steps hA p (hP p hp) hr))
  have hAA:=fun i=>actualHistoryUniformRealLowerAtWidth432 (fun p=>S.a p i) (1/100) M m (by norm_num) hM hm
    (fun p hp=>(hPole p hp).a i)
    (fun p hp=>(actualOldDiagonalHistoryUniformAUpper432 J steps hA p (hP p hp) i).trans (by dsimp [M,actualOldHistUniformPrincipalM432]; linarith))
    (fun p hp hr=>(min_le_left _ _).trans (actualOldDiagonalHistoryUniformARealLower432 J steps hA p (hP p hp) hr i))
  have hGG:=fun i=>actualHistoryUniformRealLowerAtWidth432 (fun p=>S.Ghat p i) (1/100) M m (by norm_num) hM hm
    (fun p hp=>actualHistoryGhatAnalyticAt432 S p (hPole p hp) i)
    (fun p hp=>(actualOldDiagonalHistoryUniformGhatUpper432 J steps hA hJ κmin hmin hκ p (hOpen p hp) i).trans (by dsimp [M,actualOldHistUniformPrincipalM432]; linarith))
    (fun p hp hr=>(min_le_left _ _).trans (actualOldDiagonalHistoryUniformGhatRealLower432 J steps hA κmin hmin hκ p (hOpen p hp) hr i))
  refine ⟨hB.1,?_ ,?_⟩
  · exact hB.2.1.trans (by norm_num)
  intro p hp
  exact ⟨hB.2.2 p hp,fun i=>(hAA i).2.2 p hp,fun i=>(hGG i).2.2 p hp⟩


end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldDiagonalHistoryUniformPrincipalNonzero432
