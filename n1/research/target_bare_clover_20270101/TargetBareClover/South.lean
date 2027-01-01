import TargetBareClover.Selective

/-! The opposite outer edge affects just the reversed corner on the same oriented plane. -/

namespace TargetBareClover
open TargetReconstruction Paper
open TargetReconstruction.BareTurned
noncomputable section

def south (i j : Fin 4) : Point := 1 - Pi.single i 1 - Pi.single j 1

def reversePulse (i j : Fin 4) (g : SU2) : Links :=
  fun e => if e = (south i j,j) then g⁻¹ else 1

theorem south_step (i j k : Fin 4) (s : Bool) :
    1 + displacement k s ≠ south i j := by
  intro e
  have h := congrArg height e
  rw [south,(level _ _).2,(level _ _).2] at h
  cases s
  · change height (1 + -Pi.single k 1) = _ at h
    rw [← sub_eq_add_neg,(level _ _).2] at h
    omega
  · change height (1 + Pi.single k 1) = _ at h
    rw [(level _ _).1] at h
    omega

theorem south_center (i j k : Fin 4) (g : SU2) (s : Bool) :
    edge (reversePulse i j g) 1 k s = 1 := by
  have h : (1 : Point) ≠ south i j := by
    intro e
    have t := congrArg height e
    rw [south,(level _ _).2,(level _ _).2] at t
    omega
  have d : (1 : Point) - Pi.single k 1 ≠ south i j := south_step i j k false
  cases s <;> simp [edge,reversePulse,h,d]

theorem south_path (i j k l : Fin 4) (g : SU2) (s t : Bool) :
    path (reversePulse i j g) k l s t =
      if (k = i ∧ s = false) ∧ (l = j ∧ t = false) then g else 1 := by
  rw [path,south_center,one_mul]
  cases t
  · by_cases h : l = j
    · subst l
      have e : 1 + displacement k s - Pi.single j 1 = south i j ↔ k = i ∧ s = false := by
        rw [south,sub_left_inj,sub_eq_add_neg,add_right_inj,← neg_inj]
        have a : -displacement k s = displacement k (!s) := by cases s <;> simp [displacement]
        rw [a,neg_neg,single_head]
        simp
      simp [edge,reversePulse,e]
      split <;> simp
    · simp [edge,reversePulse,h]
  · simp [edge,reversePulse,south_step]

theorem south_signal {i j k l : Fin 4} (ij : i < j) (kl : k < l)
    (g : SU2) (s t : Bool) (a : Fin 3) :
    signal a (face (reversePulse i j g) k l s t) =
      if (k = i ∧ s = false) ∧ (l = j ∧ t = false) then signal a g else 0 := by
  have e : ¬((l = i ∧ t = false) ∧ (k = j ∧ s = false)) := by
    rintro ⟨⟨rfl,_⟩,⟨rfl,_⟩⟩
    exact (not_lt.mpr ij.le) kl
  rw [face,south_path,south_path,if_neg e,inv_one,mul_one]
  split <;> simp only [zero_signal]

theorem south_clover {i j k l : Fin 4} (ij : i < j) (kl : k < l)
    (g : SU2) (a : Fin 3) :
    clover (reversePulse i j g) k l a =
      if k = i ∧ l = j then signal a g / 4 else 0 := by
  simp [clover,south_signal ij kl,ite_div]

end
end TargetBareClover

#print axioms TargetBareClover.south
#print axioms TargetBareClover.reversePulse
#print axioms TargetBareClover.south_step
#print axioms TargetBareClover.south_center
#print axioms TargetBareClover.south_path
#print axioms TargetBareClover.south_signal
#print axioms TargetBareClover.south_clover
