import Step05ActualNativeLaurentExteriorLiftWeighted432
import ActualStationaryC3C4CoupledLaurentTensor432

/-! Actual numbered full stationary tensor exterior lift; passive
numbered slots are unchanged, and the true physical exterior lift
acts on exactly the selected source. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open scoped BigOperators

def rawTopNativeLaurentTensorWeighted432 {k:ℕ}(C:ActualStationaryTensorExterior432 k)(η:ℝ):Prop:=
  ∀S:Fin (k+1)→Finset (Fin 4),Summable (fun n=>rawTopNativeLaurentWeight432 η n*|C n S|)

theorem rawTopNativeActualTensorExteriorLiftWeighted432 {k:ℕ}(g:Fin k)(s:Fin (k+1))
    (C:ActualStationaryTensorExterior432 k)(η η':ℝ)(hη':0≤η')(hη:η'<η)
    (hC:rawTopNativeLaurentTensorWeighted432 C η):
    rawTopNativeLaurentTensorWeighted432 (actualTensorExteriorLiftAt432 g s C) η':=by
  intro S
  exact rawTopNativeActualLaurentExteriorLiftWeighted432 g
    (fun n T=>C n (Function.update S s T)) η η' hη' hη
    (fun T=>hC (Function.update S s T)) (S s)

theorem rawTopNativeLaurentTensorShrink432 {k:ℕ}(C:ActualStationaryTensorExterior432 k)
    (η η':ℝ)(hη':η'≤η)(hC:rawTopNativeLaurentTensorWeighted432 C η):
    rawTopNativeLaurentTensorWeighted432 C η':=by
  intro S
  apply Summable.of_nonneg_of_le (fun _=>mul_nonneg (Real.exp_pos _).le (abs_nonneg _)) _ (hC S)
  intro n
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  unfold rawTopNativeLaurentWeight432
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hη' (by positivity))

theorem rawTopNativeLaurentTensorSubWeighted432 {k:ℕ}(C D:ActualStationaryTensorExterior432 k)
    (η:ℝ)(hC:rawTopNativeLaurentTensorWeighted432 C η)(hD:rawTopNativeLaurentTensorWeighted432 D η):
    rawTopNativeLaurentTensorWeighted432 (fun n S=>C n S-D n S) η:=by
  intro S
  apply Summable.of_nonneg_of_le (fun _=>mul_nonneg (Real.exp_pos _).le (abs_nonneg _)) _ ((hC S).add (hD S))
  intro n
  change rawTopNativeLaurentWeight432 η n*|C n S-D n S|≤_
  refine (mul_le_mul_of_nonneg_left (abs_sub _ _) (Real.exp_pos _).le).trans_eq ?_
  unfold rawTopNativeLaurentWeight432
  ring

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeActualTensorExteriorLiftWeighted432
#print axioms Step17Source.Occupied.Marked.rawTopNativeLaurentTensorSubWeighted432
