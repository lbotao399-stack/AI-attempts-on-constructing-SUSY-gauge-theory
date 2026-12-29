import XuGap.ActualCommonMeasuredStressIdentify

/-! Solve all ten symmetric components with the original trace subtraction
and κ = 2. No stress field is supplied separately. -/
noncomputable section
namespace XuGap.NativeSchwartz
set_option maxHeartbeats 1800000

variable {W : Type} [AddCommGroup W] [Module ℂ W]
    (Q bar : Fin 2 → Module.End ℂ W) (D : Fin 2 → Fin 2 → Module.End ℂ W)
    (J : Fin 2 → Fin 2 → W)

def stressEqual (a i k : Fin 2) : W :=
  (1/2:ℂ) • ((Q k (bar a (J i a))-D k a (J i a)) +
    (Q i (bar a (J k a))-D i a (J k a)))

def stressMixed (i k : Fin 2) : W :=
  actualCommonStressMixed Q bar D J i k - spinEpsilon i k •
    ((2:ℂ) • (actualCommonStressMixed Q bar D J 0 1 - actualCommonStressMixed Q bar D J 1 0))

def stressFromCurrent : SpinStress W := fun x y =>
  (Complex.I * ((2:ℝ):ℂ))⁻¹ •
    (if x.2 = y.2 then stressEqual Q bar D J x.2 x.1 y.1
     else if x.2 = 0 then stressMixed Q bar D J x.1 y.1
     else stressMixed Q bar D J y.1 x.1)

theorem stressEqual.symm (a i k : Fin 2) :
    stressEqual Q bar D J a i k = stressEqual Q bar D J a k i := by
  unfold stressEqual
  rw [add_comm]

theorem stressFromCurrent.symm (x y : SpinSlot) :
    stressFromCurrent Q bar D J x y = stressFromCurrent Q bar D J y x := by
  rcases x with ⟨i,a⟩
  rcases y with ⟨k,b⟩
  rcases (show a = 0 ∨ a = 1 from by fin_cases a <;> decide) with rfl|rfl <;>
    rcases (show b = 0 ∨ b = 1 from by fin_cases b <;> decide) with rfl|rfl <;>
    simp [stressFromCurrent,stressEqual.symm Q bar D J _ i k]

theorem stressFromCurrent.blocks :
    ActualCommonFullStressBlocks Q bar D J (stressFromCurrent Q bar D J) (κ := 2) := by
  have h : Complex.I * ((2:ℝ):ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero (by norm_num)
  refine ⟨stressFromCurrent.symm Q bar D J,?_,?_,?_⟩
  all_goals
    intro i k
    rw [stressFromCurrent,smul_smul,mul_inv_cancel₀ h,one_smul]
    simp only [Fin.zero_ne_one,if_pos,if_false]
    rfl

#print axioms XuGap.NativeSchwartz.stressEqual
#print axioms XuGap.NativeSchwartz.stressMixed
#print axioms XuGap.NativeSchwartz.stressFromCurrent
#print axioms XuGap.NativeSchwartz.stressEqual.symm
#print axioms XuGap.NativeSchwartz.stressFromCurrent.symm
#print axioms XuGap.NativeSchwartz.stressFromCurrent.blocks
end XuGap.NativeSchwartz
