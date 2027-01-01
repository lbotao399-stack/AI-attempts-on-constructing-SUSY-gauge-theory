import ActualHistoryUniformAdmissionRoster432
import ActualHistoryCumulativeFormulaComplexEq432
import ActualHistoryCumulativeNoiseMass432

/-! Actual full recursively stored rem has a uniform sup on
the one numerical complex open box for every admitted history.
Literal hard base, principal regular part, and noise suffixes
are paid once; no external remainder bound. -/
set_option maxHeartbeats 2000000
noncomputable section
namespace Step17Source.Occupied.HardTwo
open scoped BigOperators

def actualHistNoisePullCap432 (J:ℕ):ℝ:=max 1 (actualHistAliasPullConstant432 J)

def actualHistUniformRemainderConst432 (J:ℕ)(κmin:ℝ):ℝ:=
  32*Real.exp (1/50)+
  actualHistAliasPullConstant432 J*(104*Real.exp (1/50))+
  (actualHistUniformFilterConstant432 J (1/100))^2*(32*Real.exp (1/50))+
  2*actualHistNoisePullCap432 J*κmin⁻¹

theorem actualHistAliasWeightPrincipal432 (P J:ℕ)(hP:0<P):
    actualHistAliasWeight432 P J (histPrincipalAlias P hP)=1:=by
  simp [actualHistAliasWeight432,actualHistAliasRealOffset432,actualHistAliasOffset432,histPrincipalAlias]

theorem actualHistPrincipalRemainderRosterUpper432 (r:ActualHistBoxRoster432)
    (hR:ActualHistBoxRosterWidths432 r)(hOdd:r.width%2=1)(hM:actualHistBoxRosterRatioMass432 r≤1)
    (p:HistMomentum)(hp:ActualHistoryNumericalCube432 p)(i:Fin 4):
    ‖actualHistCumulativePrincipalRemainder432 (actualHistRosterAsCumulative432 r) p i‖≤
      (actualHistUniformFilterConstant432 r.J (1/100))^2*(32*Real.exp (1/50)):=by
  let P:=r.width
  let A:=actualHistUniformFilterConstant432 r.J (1/100)
  have hPr:0<(P:ℝ):=by exact_mod_cast hR.1
  have hP1:(1:ℝ)≤P:=by exact_mod_cast (show 1≤P by omega)
  have hK:=actualHistScaleNumericalCube432 P hOdd p hp
  have hR0:=actualHardTwoRemainderUpper432 (histScale P p)
    (actualHistoryNumericalCubeWide432 _ hK) (fun j=>(hK j).2) i
  have hProduct:=actualHistRosterAliasProductUpper432 r hR hOdd hM p (histPrincipalAlias P hR.1) i
    (actualHistoryNumericalCubeWide432 p hp) (fun j=>(hp j).2)
  change ‖actualHistCumulativeFilter432 (actualHistRosterAsCumulative432 r) (histAliasMomentum P p (histPrincipalAlias P hR.1)) i * actualHistCumulativeFilter432 (actualHistRosterAsCumulative432 r) (-histAliasMomentum P p (histPrincipalAlias P hR.1)) i‖ ≤ A^2*(P:ℝ)^2*(actualHistAliasWeight432 P r.J (histPrincipalAlias P hR.1))^2 at hProduct
  rw [histAliasPrincipalMomentum,actualHistAliasWeightPrincipal432,one_pow,mul_one] at hProduct
  unfold actualHistCumulativePrincipalRemainder432
  change ‖actualHistCumulativeFilter432 (actualHistRosterAsCumulative432 r) (histScale P p) i*
    actualHistCumulativeFilter432 (actualHistRosterAsCumulative432 r) (-histScale P p) i*
      actualHardTwoPoleSplit.rem (histScale P p) i/(P:ℂ)^4‖≤_
  rw [norm_div,norm_pow,Complex.norm_natCast,norm_mul]
  apply (div_le_iff₀ (by positivity : 0<(P:ℝ)^4)).mpr
  calc
    _≤(A^2*(P:ℝ)^2)*(32*Real.exp (1/50)):=
      mul_le_mul hProduct hR0 (norm_nonneg _) (by positivity)
    _≤_:=by
      have h:(P:ℝ)^2≤(P:ℝ)^4:=by
        rw [show (P:ℝ)^4=(P:ℝ)^2*(P:ℝ)^2 by ring]
        exact le_mul_of_one_le_right (sq_nonneg _) (by nlinarith)
      calc
        _= A^2*(32*Real.exp (1/50))*(P:ℝ)^2 := by ring
        _≤ A^2*(32*Real.exp (1/50))*(P:ℝ)^4 := mul_le_mul_of_nonneg_left h (by positivity)
        _=_ := by ring

theorem actualHistNoiseEndpointUniformUpper432
    (J:ℕ)(steps:List ActualOrdinaryHistoryStep)(hA:ActualHistUniformAdmission432 J steps)
    (hJ:1≤J)(κmin:ℝ)(hmin:0<κmin)(hκ:∀s∈steps,κmin≤s.κ)
    (p:HistMomentum)(hp:ActualHistoryNumericalCube432 p)(i:Fin 4)
    (n:ActualHistNoiseEndpoint432)
    (hn:n∈(steps.foldl actualHistCovStateAppend432 actualHistCovStateEmpty432).noise):
    ‖actualHistCumulativePull432 n.1 (fun _ _=>(n.2:ℂ)⁻¹) p i‖≤
      actualHistNoisePullCap432 J*κmin⁻¹/(n.1.width:ℝ)^2:=by
  obtain ⟨pre,s,tail,hSteps,rfl⟩:=actualHistNoiseSuffixWitness432 steps n hn
  have hκs:κmin≤s.κ:=hκ s (by rw [hSteps]; simp)
  have hκp:0<s.κ:=hmin.trans_le hκs
  have hInv:s.κ⁻¹≤κmin⁻¹:=(inv_le_inv₀ hκp hmin).mpr hκs
  by_cases ht:tail=[]
  · subst tail
    change ‖actualHistCumulativePull432 actualHistEmptyCumulative432
      (fun _ _=>(s.κ:ℂ)⁻¹) p i‖≤_
    rw [actualHistEmptyPull432,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hκp]
    simp only [actualHistEmptyCumulative432,Nat.cast_one,one_pow,div_one]
    exact hInv.trans (by
      unfold actualHistNoisePullCap432
      have hWidth:(actualHistCumulative432 []).width = 1 := rfl
      rw [hWidth]
      norm_num
      change κmin⁻¹ ≤ max 1 (actualHistAliasPullConstant432 J)*κmin⁻¹
      exact le_mul_of_one_le_left (inv_nonneg.mpr hmin.le) (le_max_left _ _))
  · have htail:ActualHistUniformAdmission432 J tail:=by
      apply actualHistAdmissionSuffix432 J (pre++[s]) tail
      simpa [List.append_assoc,hSteps] using hA
    obtain ⟨⟨r,hRJ,hEq,hR,hOdd,hM⟩⟩:=actualHistUniformRosterReceiptFromHistory432 J tail htail ht
    rw [hEq]
    have h:=actualHistRosterNoisePullUpper432 r hR hOdd (by simpa [hRJ] using hJ) hM
      s.κ hκp p i (actualHistoryNumericalCubeWide432 p hp) (fun j=>(hp j).2)
    rw [hRJ] at h
    apply h.trans
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact mul_le_mul (le_max_right _ _) hInv (by positivity)
      (actualHistAliasPullConstantNonnegative432 J |>.trans (le_max_right _ _))

theorem actualHistNoiseValueAbsUpper432 (ns:List ActualHistNoiseEndpoint432)
    (p:HistMomentum)(i:Fin 4)(K:ℝ)(hK:0≤K)
    (hN:∀n∈ns,‖actualHistCumulativePull432 n.1 (fun _ _=>(n.2:ℂ)⁻¹) p i‖≤
      K/(n.1.width:ℝ)^2):
    ‖actualHistNoiseValue432 ns p i‖≤K*actualHistNoiseMass432 ns:=by
  induction ns with
  | nil=>simp [actualHistNoiseValue432,actualHistNoiseMass432]
  | cons n ns ih=>
    change ‖actualHistCumulativePull432 n.1 (fun _ _=>(n.2:ℂ)⁻¹) p i+
      actualHistNoiseValue432 ns p i‖≤K*(1/(n.1.width:ℝ)^2+actualHistNoiseMass432 ns)
    exact ((norm_add_le _ _).trans (add_le_add (hN n (by simp))
      (ih (fun m hm=>hN m (by simp [hm]))))).trans_eq (by ring)

theorem actualDiagonalHistoryUniformRemainderBound432
    (J:ℕ)(steps:List ActualOrdinaryHistoryStep)(hA:ActualHistUniformAdmission432 J steps)
    (hJ:1≤J)(κmin:ℝ)(hmin:0<κmin)(hκ:∀s∈steps,κmin≤s.κ)
    (p:HistMomentum)(hp:p∈actualHistoryUniformOpenBox432)(i:Fin 4):
    ‖(actualDiagonalHistory steps).rem p i‖≤actualHistUniformRemainderConst432 J κmin:=by
  have hP:=actualHistoryUniformOpenInside432 p hp
  by_cases h0:steps=[]
  · subst steps
    have h:=actualHardTwoRemainderUpper432 p (actualHistoryNumericalCubeWide432 p hP)
      (fun j=>(hP j).2) i
    apply h.trans
    unfold actualHistUniformRemainderConst432
    have hC:0≤actualHistAliasPullConstant432 J*(104*Real.exp (1/50)):=
      mul_nonneg (actualHistAliasPullConstantNonnegative432 J) (by positivity)
    have hD:0≤(actualHistUniformFilterConstant432 J (1/100))^2*(32*Real.exp (1/50)):=by positivity
    have hN:0≤2*actualHistNoisePullCap432 J*κmin⁻¹:=by unfold actualHistNoisePullCap432; positivity
    linarith
  · have hL:∀s∈steps,s.L%2=1:=fun s hs=>(actualHistAdmissionWidths432 J steps hA s hs).1
    have hW:∀s∈steps,3≤s.L:=fun s hs=>(actualHistAdmissionWidths432 J steps hA s hs).2.1
    have hκ0:∀s∈steps,0<s.κ:=fun s hs=>hmin.trans_le (hκ s hs)
    rw [actualHistCumulativeRemainderComplexEq432 steps hL hκ0 p hp i]
    obtain ⟨⟨r,hRJ,hEq,hR,hOdd,hM⟩⟩:=actualHistUniformRosterReceiptFromHistory432 J steps hA h0
    let C:=steps.foldl actualHistCovStateAppend432 actualHistCovStateEmpty432
    have hBase:C.base=actualHistRosterAsCumulative432 r:=
      (actualDiagonalHistoryCovStateBase432 steps).trans hEq
    have hN:=actualHistNoiseValueAbsUpper432 C.noise p i
      (actualHistNoisePullCap432 J*κmin⁻¹) (by unfold actualHistNoisePullCap432; positivity)
      (fun n hn=>actualHistNoiseEndpointUniformUpper432 J steps hA hJ κmin hmin hκ p hP i n hn)
    have hMass:=actualDiagonalHistoryNoiseMassCap432 steps hW
    have hP0:0<C.base.width:=(hBase.symm ▸ hR.1)
    change ‖actualHistCumulativeNonprincipalPull432 C.base hP0 actualHardTwoPoleSplit.Gmer p i+
      actualHistCumulativePrincipalRemainder432 C.base p i+actualHistNoiseValue432 C.noise p i‖≤_
    simp only [hBase]
    have hHard:=actualHistRosterHardNonprincipalPullUpper432 r hR hOdd
      (by simpa [hRJ] using hJ) hM p i (actualHistoryNumericalCubeWide432 p hP) (fun j=>(hP j).2)
    have hPrincipal:=actualHistPrincipalRemainderRosterUpper432 r hR hOdd hM p hP i
    rw [hRJ] at hHard hPrincipal
    have hNoise:‖actualHistNoiseValue432 C.noise p i‖≤2*actualHistNoisePullCap432 J*κmin⁻¹:=
      hN.trans ((mul_le_mul_of_nonneg_left hMass (by unfold actualHistNoisePullCap432; positivity)).trans_eq
        (by ring))
    calc
      _≤‖actualHistCumulativeNonprincipalPull432 (actualHistRosterAsCumulative432 r) hR.1
          actualHardTwoPoleSplit.Gmer p i‖+
        ‖actualHistCumulativePrincipalRemainder432 (actualHistRosterAsCumulative432 r) p i‖+
        ‖actualHistNoiseValue432 C.noise p i‖:=
          (norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
      _≤_:=by unfold actualHistUniformRemainderConst432; linarith [Real.exp_pos (1/50)]

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualDiagonalHistoryUniformRemainderBound432
