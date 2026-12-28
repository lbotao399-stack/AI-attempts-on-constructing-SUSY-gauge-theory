import XuGap.ContactRecursion

/-!
# The actual two-source contact including coincident labels
-/

noncomputable section
open Matrix
namespace XuGap
open ActualFiniteSU2OverlapU01

variable (r : ActualU1FiniteRegulator) (U : r.gaugeConfig)

theorem originalJoint_two (u w g f : r.slots → ℂ) :
    originalJoint r U ![u,w] ![g,f] = originalJoint r U ![u,w] ![g,0] -
      originalProduct r U (0 : Matrix (Fin 0) r.slots ℂ) * (g ⬝ᵥ (charge *ᵥ f)) := by
  let B : Matrix (Fin 0) r.slots ℂ := 0
  have ht (a b : r.slots → ℂ) : appendedRows B a b = ![a,b] := by
    ext i j
    fin_cases i <;> rfl
  have he := originalJoint_last r U B B u w g f
  rw [ht,ht,ht,Fintype.sum_empty,add_zero,show B = 0 from rfl,originalJoint_decoupled] at he
  exact he

theorem originalJoint_reverse (u w g f : r.slots → ℂ) :
    originalJoint r U ![w,u] ![f,g] = -originalJoint r U ![u,w] ![g,f] := by
  let B : Matrix (Fin 0) r.slots ℂ := 0
  have ht (a b : r.slots → ℂ) : appendedRows B a b = ![a,b] := by
    ext i j
    fin_cases i <;> rfl
  rw [← ht,← ht,← ht,← ht,originalJoint,originalJoint,jointWord,jointWord,
    jointRows_two,jointRows_two]
  have hn := slotCount_pos r.geometry.n
  rw [slotWord_flip (jointOrder (slotOrder r.geometry.n)) (by omega) _ _
    (Sum.elim u g) (Sum.elim w f),mul_neg]

theorem originalCorrected_pair (u w : r.slots → ℂ) :
    originalCorrected r U ![u,w] = originalProduct r U ![u,w] -
      originalProduct r U (0 : Matrix (Fin 0) r.slots ℂ) * (u ⬝ᵥ (charge *ᵥ w)) := by
  have he := originalJoint_two r U w u 0 u
  rw [originalJoint_reverse r U u w u 0,originalJoint_reverse r U u w 0 0,
    zero_dotProduct,mul_zero,sub_zero,neg_inj] at he
  have hz : ![(0:r.slots → ℂ),0] = (0 : Matrix (Fin 2) r.slots ℂ) := by
    funext i
    fin_cases i <;> rfl
  rw [originalCorrected,originalJoint_two,he,hz,originalJoint_decoupled]

end XuGap

#print axioms XuGap.originalJoint_two
#print axioms XuGap.originalJoint_reverse
#print axioms XuGap.originalCorrected_pair
