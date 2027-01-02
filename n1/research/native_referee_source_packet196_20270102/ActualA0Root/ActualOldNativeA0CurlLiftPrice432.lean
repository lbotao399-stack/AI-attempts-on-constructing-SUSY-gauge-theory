import ActualOldNativeA0CurlCellDiffRead432
import ActualOldNativeA0CurlLiftWard432
import ActualOldNativeA0UniformContourDelta432
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualPhysicalFlatSymbolEntry851
open MeasureTheory
open scoped BigOperators Matrix
theorem actualOldNativeFourierIntegrable432(f:HistMomentum→ℂ)(w:ℝ)(hw:0<w)
    (hA:DifferentiableOn ℂ f (actualHistoryComplexBox432 w))(z:LiftVector):
    IntegrableOn (fun p:Momentum=>Complex.exp (-Complex.I*(dotLift p z:ℂ))*f (fun i=>(p i:ℂ))) physicalMomentumBox:=by
  have hInt:IntegrableOn (actualPhysicalScalarPartialMode432 f (w/2) z ∅) physicalMomentumBox:=by
    have hc:Continuous (actualEllPartialPoint432 (w/2) z ∅):=by
      apply continuous_pi
      intro i
      unfold actualEllPartialPoint432
      exact (Complex.continuous_ofReal.comp (continuous_apply i)).add continuous_const
    have hF:ContinuousOn (actualPhysicalScalarPartialMode432 f (w/2) z ∅) physicalMomentumBox:=
      (actualPhysicalScalarModeDiff432 f w hA z).continuousOn.comp
        hc.continuousOn (fun p hp=>actualPhysicalScalarPartialBox432 (w/2) w (by linarith) (by linarith) z ∅ p hp)
    exact hF.integrableOn_compact (by rw [actualOrdinaryEllBoxEq432]; exact isCompact_Icc)
  convert hInt using 1
  funext p
  simp [actualPhysicalScalarPartialMode432,actualPhysicalScalarComplexMode432,actualEllPartialPoint432,
    actualEllComplexDot432,dotLift,actualEllPartialEmptyPoint432]

end Step17Source.Occupied.Marked
namespace Step17Source.Occupied.HardTwo
open XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualPhysicalFlatSymbolEntry851 Step17Source.Occupied.Marked MeasureTheory
open scoped BigOperators Matrix
def actualOldNativeA0CurlDiffScalar432 (S:ActualDiagonalPoleSplit)(step:ActualOrdinaryHistoryStep)(r:LiftVector)(a i j:Fin 4)(p:HistMomentum):ℂ:=
  actualOldA0OrderedFineDiff432 [a] (fun r=>actualA0ComplexCellSymbol432 S step r p) r i j
theorem actualOldNativeA0CurlPhaseDiffRead432 (S:ActualDiagonalPoleSplit)(step:ActualOrdinaryHistoryStep)(r d:LiftVector)(I:HistFace 2)(j:Fin 4):
    (fun p:Momentum=>Complex.exp (-Complex.I*(dotLift p d:ℂ))*actualOldNativeA0CurlCell432 S step r (fun i=>(p i:ℂ)) I j)=
    (fun p=>∑i:Fin 4,∑a:Fin 4,(actualHistD1Coeff432 I i a:ℂ)*(Complex.exp (-Complex.I*(dotLift p d:ℂ))*actualOldNativeA0CurlDiffScalar432 S step r a i j (fun i=>(p i:ℂ)))):=by
  funext p
  rw [actualOldNativeA0CurlCellDiffRead432]
  simp_rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro a _
  unfold actualOldNativeA0CurlDiffScalar432
  ring
theorem actualOldNativeA0CurlDiffIntegrable432 (J:ℕ)(steps:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)(hA:ActualHistUniformAdmission432 J steps)(hJ:1≤J)(hOdd:step.L%2=1)(hL:3≤step.L)(hK:4≤step.J)(hJK:step.J≤J)(hKJ:J≤step.J+1)(κmin:ℝ)(hmin:0<κmin)(hκ:∀s∈steps,κmin≤s.κ)(hκs:κmin≤step.κ)(w:ℝ)(hw:0<w)(hwU:w≤actualOldNativeA0UniformWidth432 J step.J κmin)(r d:LiftVector)(a i j:Fin 4):
    IntegrableOn (fun p:Momentum=>Complex.exp (-Complex.I*(dotLift p d:ℂ))*actualOldNativeA0CurlDiffScalar432 (actualOldDiagonalHistory432 steps) step r a i j (fun i=>(p i:ℂ))) physicalMomentumBox:=by
  apply actualOldNativeFourierIntegrable432 _ w hw
  intro p hp
  exact (actualOldNativeA0DiffAnalytic432 (actualOldDiagonalHistory432 steps) step p (fun r=>actualOldNativeA0UniformCellAnalytic432 J steps step hA hJ hOdd hL hK hJK hKJ κmin hmin hκ hκs w hw hwU p hp r) [a] r i j).differentiableAt.differentiableWithinAt
theorem actualOldNativeA0CurlIntegrable432 (J:ℕ)(steps:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)(hA:ActualHistUniformAdmission432 J steps)(hJ:1≤J)(hOdd:step.L%2=1)(hL:3≤step.L)(hK:4≤step.J)(hJK:step.J≤J)(hKJ:J≤step.J+1)(κmin:ℝ)(hmin:0<κmin)(hκ:∀s∈steps,κmin≤s.κ)(hκs:κmin≤step.κ)(w:ℝ)(hw:0<w)(hwU:w≤actualOldNativeA0UniformWidth432 J step.J κmin)(r d:LiftVector)(I:HistFace 2)(j:Fin 4):
    IntegrableOn (fun p:Momentum=>Complex.exp (-Complex.I*(dotLift p d:ℂ))*actualOldNativeA0CurlCell432 (actualOldDiagonalHistory432 steps) step r (fun i=>(p i:ℂ)) I j) physicalMomentumBox:=by
  rw [actualOldNativeA0CurlPhaseDiffRead432]
  apply integrable_finsetSum
  intro i _
  apply integrable_finsetSum
  intro a _
  exact (actualOldNativeA0CurlDiffIntegrable432 J steps step hA hJ hOdd hL hK hJK hKJ κmin hmin hκ hκs w hw hwU r d a i j).const_mul _
def actualOldNativeA0CurlDiffCoeff432 (S:ActualDiagonalPoleSplit)(step:ActualOrdinaryHistoryStep)(r d:LiftVector)(a i j:Fin 4):ℝ:=
  (actualPhysicalScalarComplexCoeff432 (fun p:Momentum=>actualOldNativeA0CurlDiffScalar432 S step r a i j (fun i=>(p i:ℂ))) d).re
theorem actualOldNativeA0CurlLiftCoeffSum432 (J:ℕ)(steps:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)(hA:ActualHistUniformAdmission432 J steps)(hJ:1≤J)(hOdd:step.L%2=1)(hL:3≤step.L)(hK:4≤step.J)(hJK:step.J≤J)(hKJ:J≤step.J+1)(κmin:ℝ)(hmin:0<κmin)(hκ:∀s∈steps,κmin≤s.κ)(hκs:κmin≤step.κ)(w:ℝ)(hw:0<w)(hwU:w≤actualOldNativeA0UniformWidth432 J step.J κmin)(r d:LiftVector)(I:HistFace 2)(j:Fin 4):
 actualOldNativeA0CurlLiftCoeff432 (actualOldDiagonalHistory432 steps) step r d I j=∑i:Fin 4,∑a:Fin 4,(actualHistD1Coeff432 I i a:ℝ)*actualOldNativeA0CurlDiffCoeff432 (actualOldDiagonalHistory432 steps) step r d a i j:=by
  let S:=actualOldDiagonalHistory432 steps
  let D:=fun (a i:Fin 4)(p:Momentum)=>Complex.exp (-Complex.I*(dotLift p d:ℂ))*actualOldNativeA0CurlDiffScalar432 S step r a i j (fun i=>(p i:ℂ))
  let c:=fun (i a:Fin 4)=>(actualHistD1Coeff432 I i a:ℂ)
  have hID(a i:Fin 4):IntegrableOn (D a i) physicalMomentumBox:=actualOldNativeA0CurlDiffIntegrable432 J steps step hA hJ hOdd hL hK hJK hKJ κmin hmin hκ hκs w hw hwU r d a i j
  have hInt:(∫p in physicalMomentumBox,∑i:Fin 4,∑a:Fin 4,c i a*D a i p)=∑i:Fin 4,∑a:Fin 4,c i a*(∫p in physicalMomentumBox,D a i p):=by
    rw [integral_finsetSum _ (fun i _=>integrable_finsetSum _ (fun a _=>(hID a i).const_mul (c i a)))]
    apply Finset.sum_congr rfl
    intro i _
    rw [integral_finsetSum _ (fun a _=>(hID a i).const_mul (c i a))]
    simp_rw [integral_const_mul]
  unfold actualOldNativeA0CurlLiftCoeff432 actualPhysicalFourierCoefficient
  rw [actualOldNativeA0CurlPhaseDiffRead432]
  change (((1/(2*Real.pi)^4:ℝ):ℂ)*(∫p in physicalMomentumBox,∑i:Fin 4,∑a:Fin 4,c i a*D a i p)).re=_
  rw [hInt]
  simp_rw [Finset.mul_sum,Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro a _
  unfold actualOldNativeA0CurlDiffCoeff432 actualPhysicalScalarComplexCoeff432
  change ((((1/(2*Real.pi)^4:ℝ):ℂ)*(c i a*∫p in physicalMomentumBox,D a i p))).re=_
  rw [show ((1/(2*Real.pi)^4:ℝ):ℂ)*(c i a*∫p in physicalMomentumBox,D a i p)=c i a*(((1/(2*Real.pi)^4:ℝ):ℂ)*∫p in physicalMomentumBox,D a i p) by ring]
  change ((actualHistD1Coeff432 I i a:ℂ)*_).re=_
  rw [show (actualHistD1Coeff432 I i a:ℂ)=((actualHistD1Coeff432 I i a:ℝ):ℂ) by exact (Complex.ofReal_intCast _).symm,Complex.re_ofReal_mul]
theorem actualOldNativeA0CurlD1CoeffAbs432 (I:HistFace 2)(i a:Fin 4):|(actualHistD1Coeff432 I i a:ℝ)|≤1:=by
  unfold actualHistD1Coeff432
  split <;> simp [abs_pow]
def actualOldNativeA0CurlConstant432 (J K:ℕ)(κmin w:ℝ):ℝ:=
 Real.exp (2*w)*actualOldNativeA0UniformConstant432 J K κmin w*((2+Real.exp 1)*(6+2*Real.pi))*(∑'z:ℤ,actualHistIntegerWeight432 z)^4
theorem actualOldNativeA0CurlLiftCap432 (J:ℕ)(steps:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)(hA:ActualHistUniformAdmission432 J steps)(hJ:1≤J)(hOdd:step.L%2=1)(hL:3≤step.L)(hK:4≤step.J)(hJK:step.J≤J)(hKJ:J≤step.J+1)(κmin:ℝ)(hmin:0<κmin)(hκ:∀s∈steps,κmin≤s.κ)(hκs:κmin≤step.κ)(w η:ℝ)(hη:0<η)(hηw:η<w)(hwU:w≤actualOldNativeA0UniformWidth432 J step.J κmin)(r d:LiftVector)(hr:∀i,|(r i:ℝ)|≤(step.L:ℝ)/2)(I:HistFace 2)(j:Fin 4):
    |actualOldNativeA0CurlLiftCoeff432 (actualOldDiagonalHistory432 steps) step r d I j|≤16*(actualOldNativeA0CurlConstant432 J step.J κmin w/(step.L:ℝ)^2)*Real.exp (-η*(actualOrdinaryEllCoverLength432 d:ℝ)):=by
  let B:=actualOldNativeA0CurlConstant432 J step.J κmin w/(step.L:ℝ)^2*Real.exp (-η*(actualOrdinaryEllCoverLength432 d:ℝ))
  have hC(i a:Fin 4):|actualOldNativeA0CurlDiffCoeff432 (actualOldDiagonalHistory432 steps) step r d a i j|≤B:=by
    simpa [actualOldNativeA0CurlDiffCoeff432,actualOldNativeA0CurlDiffScalar432,actualOldNativeA0CurlConstant432,B] using actualOldNativeA0UniformPhysicalFineFourier432 J steps step hA hJ hOdd hL hK hJK hKJ κmin hmin hκ hκs w η hη hηw hwU [a] (by simp;omega) r d hr i j
  rw [actualOldNativeA0CurlLiftCoeffSum432 J steps step hA hJ hOdd hL hK hJK hKJ κmin hmin hκ hκs w (hη.trans hηw) hwU]
  calc
    _≤∑i:Fin 4,|∑a:Fin 4,(actualHistD1Coeff432 I i a:ℝ)*actualOldNativeA0CurlDiffCoeff432 (actualOldDiagonalHistory432 steps) step r d a i j|:=Finset.abs_sum_le_sum_abs _ _
    _≤∑i:Fin 4,∑a:Fin 4,|(actualHistD1Coeff432 I i a:ℝ)*actualOldNativeA0CurlDiffCoeff432 (actualOldDiagonalHistory432 steps) step r d a i j|:=Finset.sum_le_sum fun i _=>Finset.abs_sum_le_sum_abs _ _
    _≤∑i:Fin 4,∑a:Fin 4,B:=by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro a _
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (actualOldNativeA0CurlD1CoeffAbs432 I i a)).trans (hC i a)
    _=_:=by simp [B];ring
theorem actualOldNativeA0CurlUniformWard432 (J:ℕ)(steps:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)(hA:ActualHistUniformAdmission432 J steps)(hJ:1≤J)(hOdd:step.L%2=1)(hL:3≤step.L)(hK:4≤step.J)(hJK:step.J≤J)(hKJ:J≤step.J+1)(κmin:ℝ)(hmin:0<κmin)(hκ:∀s∈steps,κmin≤s.κ)(hκs:κmin≤step.κ)(w:ℝ)(hw:0<w)(hwU:w≤actualOldNativeA0UniformWidth432 J step.J κmin)(r z:LiftVector)(I:HistFace 2):
  (∑ j:Fin 4,(actualOldNativeA0CurlLiftCoeff432 (actualOldDiagonalHistory432 steps) step r (z-Pi.single j (1:ℤ)) I j-actualOldNativeA0CurlLiftCoeff432 (actualOldDiagonalHistory432 steps) step r z I j))=0:=by
  apply actualOldNativeA0CurlLiftDivergence432 steps step (fun s hs=>hmin.trans_le (hκ s hs)) (hmin.trans_le hκs)
  intro d j
  exact actualOldNativeA0CurlIntegrable432 J steps step hA hJ hOdd hL hK hJK hKJ κmin hmin hκ hκs w hw hwU r d I j
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldNativeA0CurlLiftCap432
#print axioms Step17Source.Occupied.HardTwo.actualOldNativeA0CurlUniformWard432
