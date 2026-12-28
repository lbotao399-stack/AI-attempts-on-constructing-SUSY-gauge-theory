import TurnSpin

/-!
# Gauge translations and reflection of the second charge
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 400000
set_option maxRecDepth 4000

open Module Submodule Finset
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {α β : Type} [Fintype α] [Fintype β]
open XuGap.MagneticSpin947 (Spin gamma g1 g2 g3 g4)
open XuGap.MagneticGammaHermitian947 (gammaLI)

def spinFree (T : Directions (Section α)) : Prop :=
  ∀ i (f : Spin →L[ℂ] Spin) (u : Section α), T i (spinOp f u) = spinOp f (T i u)

theorem spin_backward {T : Directions (Section α)} (a : spinFree T)
    (i : Fin 4) (f : Spin →L[ℂ] Spin) (u : Section α) :
    (T i).symm (spinOp f u) = spinOp f ((T i).symm u) := by
  apply (T i).injective
  rw [a i f ((T i).symm u),LinearIsometryEquiv.apply_symm_apply,LinearIsometryEquiv.apply_symm_apply]

theorem reverse_spin {T : Directions (Section α)} (a : spinFree T) : spinFree (reverseTwo T) := by
  intro i f u
  unfold reverseTwo
  split
  · exact spin_backward a i f u
  · exact a i f u


variable {T : Directions (Section α)}

theorem reverse_entry (a : spinFree T) (i : Fin 4) (u : Section α) :
    meanDelta (T i) (layerTurn u) = layerTurn (meanDelta (T i) u) := by
  rw [meanDelta,meanDelta,map_smul,map_sub]
  unfold layerTurn
  rw [a i turnUnit.toContinuousLinearMap u,spin_backward a]

theorem reverse_center (T : Directions E) (i : Fin 4) (u : E) :
    meanDelta (reverseTwo T i) u = if reverseAxis i then -meanDelta (T i) u else meanDelta (T i) u := by
  unfold reverseTwo
  split_ifs
  · change (1/2:ℂ) • ((T i).symm u - T i u) = -((1/2:ℂ) • (T i u - (T i).symm u))
    rw [←smul_neg,neg_sub]
  · rfl

theorem reverse_slash (a : spinFree T) (u : Section α) :
    discreteSlash T (layerTurn u) = layerTurn (discreteSlash (reverseTwo T) u) := by
  rw [discreteSlash,discreteSlash,map_sum]
  apply sum_congr rfl
  intro i _
  rw [reverse_entry a,reverse_center]
  apply PiLp.ext
  intro x
  rw [layerTurn_eval,spinOp_apply,spinOp_apply,layerTurn_eval]
  split_ifs with h
  · simpa only [h,if_true,PiLp.neg_apply] using turn_gamma i (meanDelta (T i) u x)
  · simpa only [h,if_false] using turn_gamma i (meanDelta (T i) u x)

theorem reversed_lap (a : spinFree T) (i : Fin 4) (u : Section α) :
    laplace (T i) (layerTurn u) = layerTurn (laplace (reverseTwo T i) u) := by
  rw [laplace,laplace,map_add,map_sub,map_smul]
  unfold layerTurn reverseTwo
  rw [a i turnUnit.toContinuousLinearMap u,spin_backward a]
  split
  · rw [LinearIsometryEquiv.symm_symm]
    abel
  · rfl

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.spin_backward
#print axioms XuGap.MagneticGrid.reverse_spin
#print axioms XuGap.MagneticGrid.reverse_entry
#print axioms XuGap.MagneticGrid.reverse_center
#print axioms XuGap.MagneticGrid.reverse_slash
#print axioms XuGap.MagneticGrid.reversed_lap
