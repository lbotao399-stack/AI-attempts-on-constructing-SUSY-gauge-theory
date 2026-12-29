import XuGap.ActualFarGridSymbol
noncomputable section
open MeasureTheory Filter Topology Finset
namespace XuGap
theorem actualFarWave_sum (s:Finset (Fin 4)) (a:Fin 4→FourMomentum) (p:FourMomentum):
    translationWave (∑ i∈s,a i) p=∏ i∈s,translationWave (a i) p:=by
  induction s using Finset.induction_on with
  | empty=>simp [translationWave_zero]
  | insert x s hx ih=>rw [Finset.sum_insert hx,Finset.prod_insert hx,translationWave_add,ih]

theorem actualFarGrid_wave (n:ℕ) (j:Fin 4→Fin (actualFarN n)) (p:FourMomentum):
    translationWave (actualFarPoint n j) p=
      translationWave (actualFarShift n) p*
        ∏ a:Fin 4,timePhase (component a p) (((j a:ℕ):ℝ)/((n:ℝ)+1)):=by
  rw [actualFarPoint,translationWave_add,actualFarWave_sum]
  simp_rw [axis_wave]

#print axioms XuGap.actualFarWave_sum
#print axioms XuGap.actualFarGrid_wave
end XuGap
