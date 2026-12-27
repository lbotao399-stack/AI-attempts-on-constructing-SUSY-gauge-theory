import XuGap.HookFields
import Mathlib.Tactic.FieldSimp

/-!
# The relative coefficient in the real tensor

For ζ = i the physical charges of Appendix D.1 are obtained by
removing two factors exp(iπ/4). The physical p is −i∂. Thus the
descent variation of the derivative curl is minus the physical
variation of the momentum curl. Conjugation gives ζ = −i. In both
cases c = 3/(4 ζ κ ζ) = −3/(4κ) is real.
-/
noncomputable section
namespace XuGap
variable {X : Type*} [AddCommGroup X] [Module ℂ X]

theorem hook_coefficient {ζ : ℂ} (hz : ζ^2 = -1) {κ : ℝ} (hk : κ ≠ 0) :
    (-2*ζ*(κ:ℂ)) * ((-3/(4*(κ:ℂ)))*ζ) = -3/2 := by
  have h : (κ:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk
  calc
    _ = (3/2:ℂ)*ζ^2 := by field_simp; ring
    _ = _ := by rw [hz]; ring

variable {d : Fin 4 → Module.End ℂ X} {T : Fin 4 → Fin 4 → X} {J : Fin 4 → X}
    {κ : ℝ} {ζ a b : ℂ}

/-- The symmetric and alternating parts of the *same* second
variation. The alternating part comes from the FZ anomaly equation.
The symmetric part fixes the normalization of T. -/
structure StressRead (d : Fin 4 → Module.End ℂ X) (T : Fin 4 → Fin 4 → X)
    (J : Fin 4 → X) (κ : ℝ) (ζ a b : ℂ) where
  A : Fin 2 → Fin 2 → X
  alt : A 0 1 - A 1 0 = (2:ℂ) • (spinD d ζ a b 1 (spinJ J ζ a b 0) -
    spinD d ζ a b 0 (spinJ J ζ a b 1))
  symm : ∀ i j, A i j + A j i =
    (2*ζ*κ) • stressSlot T ζ a b i j + spinD d ζ a b j (spinJ J ζ a b i) +
      spinD d ζ a b i (spinJ J ζ a b j)
  commute : ∀ i j, Commute (spinD d ζ a b i) (spinD d ζ a b j)

variable (F : StressRead d T J κ ζ a b)

theorem StressRead.resolve (i j : Fin 2) :
    F.A i j = (ζ*κ) • stressSlot T ζ a b i j +
      (3/2:ℂ) • spinD d ζ a b j (spinJ J ζ a b i) -
      (1/2:ℂ) • spinD d ζ a b i (spinJ J ζ a b j) := by
  have h : F.A i j - F.A j i = (2:ℂ) • (spinD d ζ a b j (spinJ J ζ a b i) -
      spinD d ζ a b i (spinJ J ζ a b j)) := by
    fin_cases i <;> fin_cases j
    · simp
    · exact F.alt
    · simpa only [neg_sub,← smul_neg] using congrArg Neg.neg F.alt
    · simp
  linear_combination (norm := module) (1/2:ℂ) • F.symm i j + (1/2:ℂ) • h

def StressRead.curl (j : Fin 2) :=
  spinD d ζ a b 1 (F.A 0 j) - spinD d ζ a b 0 (F.A 1 j)

theorem StressRead.derivative (j : Fin 2) :
    F.curl j = -(ζ*κ) • (stressPair d T).spin ζ a b j -
      (3/2:ℂ) • (axialPair d J).spin ζ a b j := by
  have h (i l : Fin 2) (v : X) : spinD d ζ a b i (spinD d ζ a b l v) =
      spinD d ζ a b l (spinD d ζ a b i v) :=
    DFunLike.congr_fun (F.commute i l).eq v
  rw [curl,F.resolve,F.resolve,stress_pair_spin,axial_pair_spin]
  simp only [map_add,map_smul,map_sub]
  rw [h 1 j (spinJ J ζ a b 0),h 0 j (spinJ J ζ a b 1),h 1 0 (spinJ J ζ a b j)]
  module

theorem StressRead.identify (hz : ζ^2 = -1) (hk : κ ≠ 0) (j : Fin 2) :
    F.curl j = (-2*ζ*κ) • (rawHook d T J κ).spin ζ a b j := by
  rw [F.derivative,rawHook,hook_mix_spin _ _ _ hz,smul_add,smul_smul,smul_smul,
    hook_coefficient hz hk]
  module

theorem StressRead.transfer (hz : ζ^2 = -1) (hk : κ ≠ 0) (W : Submodule ℂ X)
    (j : Fin 2) (h : F.curl j ∈ W) : (rawHook d T J κ).spin ζ a b j ∈ W := by
  have hζ : ζ ≠ 0 := by
    intro e
    rw [e] at hz
    norm_num at hz
  have hn : -2*ζ*(κ:ℂ) ≠ 0 := mul_ne_zero
    (mul_ne_zero (by norm_num) hζ) (Complex.ofReal_ne_zero.mpr hk)
  rw [F.identify hz hk] at h
  exact (W.smul_mem_iff hn).mp h

#print axioms XuGap.hook_coefficient
#print axioms XuGap.StressRead.resolve
#print axioms XuGap.StressRead.derivative
#print axioms XuGap.StressRead.identify
#print axioms XuGap.StressRead.transfer
end XuGap
