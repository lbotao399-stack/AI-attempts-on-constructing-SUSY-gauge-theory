import XuGap.ActualGroundFarMeanPairLiteral
import XuGap.ActualFarMeanFinite
import XuGap.ActualFarGridWave
noncomputable section
open Finset
namespace XuGap

theorem actualFarProductSum {I:Type} [Fintype I] (a b c d:I→ℂ):
    ∑ j:I×I×I×I,a j.1*b j.2.1*c j.2.2.1*d j.2.2.2=
      (∑ j,a j)*(∑ j,b j)*(∑ j,c j)*(∑ j,d j):=by
  simp only [Fintype.sum_prod_type,←Finset.sum_mul,←Finset.mul_sum]

def actualFarLiteralSymbol (n:ℕ) (p:FourMomentum):ℂ:=
  (((actualFarN n:ℝ)⁻¹)^4:ℝ) *
    ∑ j:ActualGridIndex n,translationWave (actualFarPoint n (actualGridTuple n j)) p

theorem actualFarLiteralSymbol_eq (n:ℕ):actualFarLiteralSymbol n=actualFarSymbol n:=by
  funext p
  let f (a:Fin 4) (j:Fin (actualFarN n)):=timePhase (component a p) (((j:ℕ):ℝ)/((n:ℝ)+1))
  have hw (j:ActualGridIndex n):translationWave (actualFarPoint n (actualGridTuple n j)) p=
      translationWave (actualFarShift n) p*(f 0 j.1*f 1 j.2.1*f 2 j.2.2.1*f 3 j.2.2.2):=by
    rw [actualFarGrid_wave,Fin.prod_univ_four]
    rfl
  unfold actualFarLiteralSymbol
  simp_rw [hw,←Finset.mul_sum]
  rw [actualFarProductSum]
  unfold actualFarSymbol
  rw [Fin.prod_univ_four,actualFarMean_finite,actualFarMean_finite,actualFarMean_finite,actualFarMean_finite]
  change (((actualFarN n:ℝ)⁻¹)^4:ℝ)*(translationWave (actualFarShift n) p*
      ((∑ j,f 0 j)*(∑ j,f 1 j)*(∑ j,f 2 j)*(∑ j,f 3 j)))=_
  push_cast
  ring

#print axioms XuGap.actualFarProductSum
#print axioms XuGap.actualFarLiteralSymbol_eq
end XuGap
