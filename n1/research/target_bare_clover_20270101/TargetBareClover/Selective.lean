import TargetBareClover.Support
import TargetBareClover.Tests

/-! Isolation of one oriented component by a single edge, with a quantitative discrepancy for the forward representative. -/

namespace TargetBareClover
open TargetReconstruction Paper
open TargetReconstruction.BareTurned
noncomputable section

theorem pulse_signal {i j k l : Fin 4} (ij : i < j) (kl : k < l)
    (g : SU2) (s t : Bool) (a : Fin 3) :
    signal a (face (pulse i j g) k l s t) =
      if (k = i ∧ s = true) ∧ (l = j ∧ t = true) then signal a g else 0 := by
  have e : ¬((l = i ∧ t = true) ∧ (k = j ∧ s = true)) := by
    rintro ⟨⟨rfl,_⟩,⟨rfl,_⟩⟩
    exact (not_lt.mpr ij.le) kl
  rw [face,pulse_path,pulse_path,if_neg e,inv_one,mul_one]
  split <;> simp only [zero_signal]

theorem pulse_clover {i j k l : Fin 4} (ij : i < j) (kl : k < l)
    (g : SU2) (a : Fin 3) :
    clover (pulse i j g) k l a =
      if k = i ∧ l = j then signal a g / 4 else 0 := by
  simp [clover,pulse_signal ij kl,ite_div]

theorem test_strength (U : Links) (i j k r : Fin 4) (a : Fin 3) :
    first r a (evaluate U (strength i j k)) =
    if k = r then clover U i j a else 0 := by
  by_cases e : k = r
  · subst k
    simp [first_strength]
  · simp only [read_strength,map_sum,map_smul,as_psi,first_psi]
    simp [e]

theorem mismatch {i j : Fin 4} (ij : i < j) (α : Fin 4) (g : SU2) :
    first α 2 (evaluate (pulse i j g)
      (forward (.strength i j α) - centered (.strength i j α))) =
      3 * signal 2 g / 4 := by
  simp only [forward,centered,map_sub,read_rooted,first_strength,
    pulse_clover ij ij,pulse_signal ij ij,map_sum,map_smul,as_psi,first_psi]
  simp
  ring

theorem distinct {i j : Fin 4} (ij : i < j) (α : Fin 4) :
    forward (.strength i j α) ≠ centered (.strength i j α) := by
  intro e
  have h := mismatch ij α phaseLink
  rw [e,sub_self,map_zero,map_zero,phase_signal] at h
  norm_num at h

end
end TargetBareClover

#print axioms TargetBareClover.pulse_signal
#print axioms TargetBareClover.pulse_clover
#print axioms TargetBareClover.test_strength
#print axioms TargetBareClover.mismatch
#print axioms TargetBareClover.distinct
