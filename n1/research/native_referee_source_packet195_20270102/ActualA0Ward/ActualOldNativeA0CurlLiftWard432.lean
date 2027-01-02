import ActualOldNativeA0CurlCellWard432
import ActualOrdinaryA0PhysicalScalarAbsCore432
import ActualPhysicalTorusCore432
noncomputable section
namespace Step17Source.Occupied.HardTwo
open XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualPhysicalFlatSymbolEntry851 Step17Source.Occupied.Marked MeasureTheory
open scoped BigOperators Matrix
def actualOldNativeA0CurlLiftCoeff432 (S:ActualDiagonalPoleSplit)(step:ActualOrdinaryHistoryStep)(r z:LiftVector)(I:HistFace 2)(j:Fin 4):ℝ:=
  actualPhysicalFourierCoefficient (fun p=>actualOldNativeA0CurlCell432 S step r (fun i=>(p i:ℂ))) z I j
theorem actualOldNativeA0CurlPhaseShift432 (p:Momentum)(z:LiftVector)(j:Fin 4):Complex.exp (-Complex.I*(dotLift p (z-Pi.single j (1:ℤ)):ℂ))=Complex.exp (-Complex.I*(dotLift p z:ℂ))*Complex.exp (Complex.I*(p j:ℂ)):=by
  have he:dotLift p (z-Pi.single j (1:ℤ))=dotLift p z-p j:=by
    unfold dotLift
    simp only [Pi.sub_apply,Int.cast_sub,mul_sub,Finset.sum_sub_distrib]
    congr 1
    rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hk; simp [hk]
    · simp
  rw [he]
  push_cast
  rw [←Complex.exp_add]
  congr 1
  ring
theorem actualOldNativeA0CurlLiftDivergence432 (steps:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)(hκ:∀s∈steps,0<s.κ)(hκ':0<step.κ)(r z:LiftVector)(I:HistFace 2)
   (hI:∀ (d:LiftVector)(j:Fin 4),IntegrableOn (fun p:Momentum=>Complex.exp (-Complex.I*(dotLift p d:ℂ))*actualOldNativeA0CurlCell432 (actualOldDiagonalHistory432 steps) step r (fun i=>(p i:ℂ)) I j) physicalMomentumBox):
  (∑ j:Fin 4,(actualOldNativeA0CurlLiftCoeff432 (actualOldDiagonalHistory432 steps) step r (z-Pi.single j (1:ℤ)) I j-actualOldNativeA0CurlLiftCoeff432 (actualOldDiagonalHistory432 steps) step r z I j))=0:=by
  let F:=fun (p:Momentum)(j:Fin 4)=>actualOldNativeA0CurlCell432 (actualOldDiagonalHistory432 steps) step r (fun i=>(p i:ℂ)) I j
  let C:ℂ:=((1/(2*Real.pi)^4:ℝ):ℂ)
  let f:=fun (j:Fin 4)(p:Momentum)=>Complex.exp (-Complex.I*(dotLift p z:ℂ))*(F p j*histQ (fun i=>(p i:ℂ)) j)
  have he (j:Fin 4):f j=(fun p=>Complex.exp (-Complex.I*(dotLift p (z-Pi.single j (1:ℤ)):ℂ))*F p j-Complex.exp (-Complex.I*(dotLift p z:ℂ))*F p j):=by
    funext p
    unfold f
    rw [actualOldNativeA0CurlPhaseShift432]
    simp only [histQ]
    ring
  have hInt (j:Fin 4):IntegrableOn (f j) physicalMomentumBox:=by
    rw [he]
    exact (hI _ j).sub (hI z j)
  have hDiff (j:Fin 4):actualOldNativeA0CurlLiftCoeff432 (actualOldDiagonalHistory432 steps) step r (z-Pi.single j (1:ℤ)) I j-actualOldNativeA0CurlLiftCoeff432 (actualOldDiagonalHistory432 steps) step r z I j=(C*∫p in physicalMomentumBox,f j p).re:=by
    unfold actualOldNativeA0CurlLiftCoeff432 actualPhysicalFourierCoefficient
    rw [←Complex.sub_re,←mul_sub,he,integral_sub (hI _ j) (hI z j)]
  simp_rw [hDiff]
  rw [←Complex.re_sum,←Finset.mul_sum,←integral_finsetSum _ (fun j _=>hInt j)]
  have hzero: (∫p in physicalMomentumBox,∑ j:Fin 4,f j p)=0:=by
    calc
      _=∫p in physicalMomentumBox,(0:ℂ):=by
        apply setIntegral_congr_fun actualPhysicalBoxCompact432.measurableSet
        intro p hp
        have hW:=congrArg (fun A:Matrix (HistFace 2) Unit ℂ=>A I ()) (actualOldNativeA0CurlCellWard432 steps step hκ hκ' r (fun i=>(p i:ℂ)) (actualA0PhysicalBoxReal432 p hp))
        change (∑ j:Fin 4,F p j*histQ (fun i=>(p i:ℂ)) j)=0 at hW
        change (∑ j:Fin 4,Complex.exp (-Complex.I*(dotLift p z:ℂ))*(F p j*histQ (fun i=>(p i:ℂ)) j))=0
        rw [←Finset.mul_sum,hW,mul_zero]
      _=0:=by simp
  rw [hzero,mul_zero,Complex.zero_re]
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldNativeA0CurlLiftDivergence432
