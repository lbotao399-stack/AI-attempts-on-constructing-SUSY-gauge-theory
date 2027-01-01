import ActualOldNativeTUniformRootPrice432
import ActualOldNativeDiscreteTaylor432

/-! Actual Fourier coefficient is linear in each true integrable
cell entry. This commutes ordered difference with the literal
physical integral; no replacing actual coefficient by a cap. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualPhysicalFlatSymbolEntry851
open MeasureTheory
open scoped BigOperators Matrix

def actualOldNativeComplexSequenceDiff432 {A:Type} [AddGroup A] (f:ℕ→A):ℕ→A:=
  fun n=>f (n+1)-f n

def actualOldNativeComplexOrderedDiff432 {A:Type}[AddGroup A]:ℕ→(ℕ→A)→ℕ→A
  | 0,f=>f
  | k+1,f=>actualOldNativeComplexOrderedDiff432 k (actualOldNativeComplexSequenceDiff432 f)

theorem actualOldNativeRealFourierSub432(f g:Momentum→ℂ)(z:LiftVector)
    (hf:IntegrableOn (fun p=>Complex.exp (-Complex.I*(dotLift p z:ℂ))*f p) physicalMomentumBox)
    (hg:IntegrableOn (fun p=>Complex.exp (-Complex.I*(dotLift p z:ℂ))*g p) physicalMomentumBox):
    (actualPhysicalScalarComplexCoeff432 (f-g) z).re=
      (actualPhysicalScalarComplexCoeff432 f z).re-(actualPhysicalScalarComplexCoeff432 g z).re:=by
  unfold actualPhysicalScalarComplexCoeff432
  simp only [Pi.sub_apply,mul_sub,integral_sub hf hg,Complex.sub_re]

theorem actualOldNativeRealFourierOrderedDifference432(f:ℕ→Momentum→ℂ)(z:LiftVector)
    (h:∀n,IntegrableOn (fun p=>Complex.exp (-Complex.I*(dotLift p z:ℂ))*f n p) physicalMomentumBox)
    (P n:ℕ):
    actualOldNatOrderedDifference432 P (fun n=>(actualPhysicalScalarComplexCoeff432 (f n) z).re) n=
      (actualPhysicalScalarComplexCoeff432 (actualOldNativeComplexOrderedDiff432 P f n) z).re:=by
  induction P generalizing f n with
  | zero=>rfl
  | succ P ih=>
    have hInt:∀n,IntegrableOn (fun p=>Complex.exp (-Complex.I*(dotLift p z:ℂ))*
      actualOldNativeComplexSequenceDiff432 f n p) physicalMomentumBox:=by
      intro n
      convert (h (n+1)).sub (h n) using 1
      funext p
      simp [actualOldNativeComplexSequenceDiff432,Pi.sub_apply,mul_sub]
    simp only [actualOldNatOrderedDifference432,actualOldNativeComplexOrderedDiff432]
    rw [show actualOldNatDifference432 (fun n=>(actualPhysicalScalarComplexCoeff432 (f n) z).re)=
      (fun n=>(actualPhysicalScalarComplexCoeff432 (actualOldNativeComplexSequenceDiff432 f n) z).re) from
      funext (fun n=>(actualOldNativeRealFourierSub432 (f (n+1)) (f n) z (h (n+1)) (h n)).symm)]
    exact ih _ hInt n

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
#print axioms Step17Source.Occupied.Marked.actualOldNativeRealFourierOrderedDifference432
#print axioms Step17Source.Occupied.Marked.actualOldNativeFourierIntegrable432
