import ActualHistoryUniformPrincipalABounds432
import ActualHistoryUniformBoxCauchyShrink432
import ActualDiagonalHistoryRealPositiveSplit432

/-! Actual Ghat upper/lower and simultaneous uniform complex
nonvanishing of a,b,Ghat. The same explicit width is fixed
from stage constants before any admissible history choice. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo

def actualHistUniformGhatUpper432 (J:ℕ)(κmin:ℝ):ℝ:=
  actualHistUniformAUpper432 J+100*Real.exp 6*actualHistUniformRemainderConst432 J κmin

theorem actualHistUniformGhatUpperPositive432 (J:ℕ)(κmin:ℝ)(hmin:0<κmin):
    0<actualHistUniformGhatUpper432 J κmin:=by
  have hA:0<actualHistUniformAUpper432 J:=(Real.exp_pos (1/50)).trans_le (le_max_left _ _)
  have hR:0≤actualHistUniformRemainderConst432 J κmin:=by
    unfold actualHistUniformRemainderConst432
    have hC:=actualHistAliasPullConstantNonnegative432 J
    unfold actualHistNoisePullCap432
    positivity
  unfold actualHistUniformGhatUpper432
  exact add_pos_of_pos_of_nonneg hA (by positivity)

theorem actualHistoryUniformBoxEq432:
    actualHistoryComplexBox432 (1/100)=actualHistoryUniformOpenBox432:=by
  ext p
  change (∀i,|(p i).re|<Real.pi+1/100 ∧ |(p i).im|<1/100)↔_
  simp only [actualHistoryUniformOpenBox432,actualHistoryOpenRectBox432,Set.mem_setOf_eq,actualHistoryComplexRectangle432,abs_lt]
  constructor <;> intro h i <;> specialize h i
  · exact ⟨by linarith [h.1.1],h.1.2,h.2.1,h.2.2⟩
  · exact ⟨⟨by linarith [h.1],h.2.1⟩,h.2.2.1,h.2.2.2⟩

theorem actualDiagonalHistoryUniformGhatUpper432 (J:ℕ)(steps:List ActualOrdinaryHistoryStep)
    (hA:ActualHistUniformAdmission432 J steps)(hJ:1≤J)
    (κmin:ℝ)(hmin:0<κmin)(hκ:∀s∈steps,κmin≤s.κ)
    (p:HistMomentum)(hp:p∈actualHistoryUniformOpenBox432)(i:Fin 4):
    ‖(actualDiagonalHistory steps).Ghat p i‖≤actualHistUniformGhatUpper432 J κmin:=by
  have hP:=actualHistoryUniformOpenInside432 p hp
  unfold ActualDiagonalPoleSplit.Ghat actualHistUniformGhatUpper432
  calc
    _≤‖(actualDiagonalHistory steps).a p i‖+
      ‖(actualDiagonalHistory steps).s p*(actualDiagonalHistory steps).rem p i‖:=norm_add_le _ _
    _≤_:=by
      rw [norm_mul]
      exact add_le_add (actualDiagonalHistoryUniformAUpper432 J steps hA p hP i)
        (mul_le_mul (actualDiagonalHistoryUniformSUpper432 steps p hP)
          (actualDiagonalHistoryUniformRemainderBound432 J steps hA hJ κmin hmin hκ p hp i)
          (norm_nonneg _) (by positivity))

theorem actualDiagonalHistoryUniformGhatRealLower432 (J:ℕ)(steps:List ActualOrdinaryHistoryStep)
    (hA:ActualHistUniformAdmission432 J steps)
    (κmin:ℝ)(hmin:0<κmin)(hκ:∀s∈steps,κmin≤s.κ)
    (p:HistMomentum)(hp:p∈actualHistoryUniformOpenBox432)(hr:∀i,(p i).im=0)(i:Fin 4):
    actualHistUniformALower432 J≤‖(actualDiagonalHistory steps).Ghat p i‖:=by
  let S:=actualDiagonalHistory steps
  have hPos:=actualDiagonalHistoryPositiveSplit432 steps
    (fun s hs=>hmin.trans_le (hκ s hs)) p (actualHistoryUniformRealInside432 p hp hr)
  obtain ⟨a,ha,hea⟩:=hPos.a i
  obtain ⟨s,hs,hes⟩:=hPos.s
  obtain ⟨r,hr0,her⟩:=hPos.rem i
  have hAlow:=actualDiagonalHistoryUniformARealLower432 J steps hA p
    (actualHistoryUniformOpenInside432 p hp) hr i
  change actualHistUniformALower432 J≤‖S.a p i‖ at hAlow
  rw [hea,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ha] at hAlow
  change _≤‖S.a p i+S.s p*S.rem p i‖
  rw [hea,hes,her,←Complex.ofReal_mul,←Complex.ofReal_add,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (by positivity)]
  nlinarith [mul_nonneg hs hr0]

def actualHistUniformPrincipalM432 (J:ℕ)(κmin:ℝ):ℝ:=
  1+actualHistUniformAUpper432 J+actualHistUniformBUpper432 J+
    actualHistUniformGhatUpper432 J κmin

def actualHistUniformPrincipalm432 (J:ℕ):ℝ:=
  min (actualHistUniformALower432 J) (actualHistUniformBLower432 J)

def actualHistUniformPrincipalWidth432 (J:ℕ)(κmin:ℝ):ℝ:=
  actualHistoryUniformShrinkWidth432 (1/100) (actualHistUniformPrincipalM432 J κmin)
    (actualHistUniformPrincipalm432 J)

theorem actualHistUniformPrincipalmPositive432 (J:ℕ):0<actualHistUniformPrincipalm432 J:=
  lt_min (actualHistUniformALowerPositive432 J) (actualHistUniformBLowerPositive432 J)

theorem actualHistUniformPrincipalMNonnegative432 (J:ℕ)(κmin:ℝ)(hmin:0<κmin):
    0≤actualHistUniformPrincipalM432 J κmin:=by
  have hG:=actualHistUniformGhatUpperPositive432 J κmin hmin
  have hA:0≤actualHistUniformAUpper432 J:=(Real.exp_pos (1/50)).le.trans (le_max_left _ _)
  have hB:0≤actualHistUniformBUpper432 J:=(by norm_num:0≤(1:ℝ)).trans (le_max_left _ _)
  unfold actualHistUniformPrincipalM432
  linarith

/-- Uniform explicit width independent of the actual list of
finer widths, and literal b,a,Ghat lower there. -/
theorem actualDiagonalHistoryUniformPrincipalNonzero432
    (J:ℕ)(steps:List ActualOrdinaryHistoryStep)(hA:ActualHistUniformAdmission432 J steps)
    (hJ:1≤J)(κmin:ℝ)(hmin:0<κmin)(hκ:∀s∈steps,κmin≤s.κ):
    0<actualHistUniformPrincipalWidth432 J κmin ∧
    actualHistUniformPrincipalWidth432 J κmin≤1/200 ∧
    ∀p∈actualHistoryComplexBox432 (actualHistUniformPrincipalWidth432 J κmin),
      actualHistUniformPrincipalm432 J/2≤‖(actualDiagonalHistory steps).b p‖∧
      (∀i,actualHistUniformPrincipalm432 J/2≤‖(actualDiagonalHistory steps).a p i‖)∧
      (∀i,actualHistUniformPrincipalm432 J/2≤‖(actualDiagonalHistory steps).Ghat p i‖):=by
  let S:=actualDiagonalHistory steps
  let M:=actualHistUniformPrincipalM432 J κmin
  let m:=actualHistUniformPrincipalm432 J
  have hM:0≤M:=actualHistUniformPrincipalMNonnegative432 J κmin hmin
  have hm:0<m:=actualHistUniformPrincipalmPositive432 J
  have hL:∀s∈steps,s.L%2=1:=fun s hs=>(actualHistAdmissionWidths432 J steps hA s hs).1
  have hP:∀p∈actualHistoryComplexBox432 (1/100),ActualHistoryNumericalCube432 p:=by
    intro p hp
    exact actualHistoryUniformOpenInside432 p (actualHistoryUniformBoxEq432 ▸ hp)
  have hOpen:∀p∈actualHistoryComplexBox432 (1/100),p∈actualHistoryUniformOpenBox432:=by
    intro p hp; exact actualHistoryUniformBoxEq432 ▸ hp
  have hPole:∀p∈actualHistoryComplexBox432 (1/100),ActualHistoryPoleAnalyticAt432 S p:=
    fun p hp=>actualDiagonalHistoryUniformPoleAnalytic432 steps hL p (hP p hp)
  have hGU:=actualHistUniformGhatUpperPositive432 J κmin hmin
  have hAU:0≤actualHistUniformAUpper432 J:=(Real.exp_pos (1/50)).le.trans (le_max_left _ _)
  have hBU:0≤actualHistUniformBUpper432 J:=(by norm_num:0≤(1:ℝ)).trans (le_max_left _ _)
  have hB:=actualHistoryUniformRealLowerAtWidth432 S.b (1/100) M m (by norm_num) hM hm
    (fun p hp=>(hPole p hp).b)
    (fun p hp=>(actualDiagonalHistoryUniformBUpper432 J steps hA p (hP p hp)).trans (by dsimp [M,actualHistUniformPrincipalM432]; linarith))
    (fun p hp hr=>(min_le_right _ _).trans (actualDiagonalHistoryUniformBRealLower432 J steps hA p (hP p hp) hr))
  have hAA:=fun i=>actualHistoryUniformRealLowerAtWidth432 (fun p=>S.a p i) (1/100) M m (by norm_num) hM hm
    (fun p hp=>(hPole p hp).a i)
    (fun p hp=>(actualDiagonalHistoryUniformAUpper432 J steps hA p (hP p hp) i).trans (by dsimp [M,actualHistUniformPrincipalM432]; linarith))
    (fun p hp hr=>(min_le_left _ _).trans (actualDiagonalHistoryUniformARealLower432 J steps hA p (hP p hp) hr i))
  have hGG:=fun i=>actualHistoryUniformRealLowerAtWidth432 (fun p=>S.Ghat p i) (1/100) M m (by norm_num) hM hm
    (fun p hp=>actualHistoryGhatAnalyticAt432 S p (hPole p hp) i)
    (fun p hp=>(actualDiagonalHistoryUniformGhatUpper432 J steps hA hJ κmin hmin hκ p (hOpen p hp) i).trans (by dsimp [M,actualHistUniformPrincipalM432]; linarith))
    (fun p hp hr=>(min_le_left _ _).trans (actualDiagonalHistoryUniformGhatRealLower432 J steps hA κmin hmin hκ p (hOpen p hp) hr i))
  refine ⟨hB.1,?_ ,?_⟩
  · exact hB.2.1.trans (by norm_num)
  intro p hp
  exact ⟨hB.2.2 p hp,fun i=>(hAA i).2.2 p hp,fun i=>(hGG i).2.2 p hp⟩

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualDiagonalHistoryUniformPrincipalNonzero432
