import XuGap.HookShell

/-!
# Lorentzian metric and oriented Hodge components in the Pauli basis
-/
noncomputable section
open MeasureTheory Real Filter Topology
open scoped ComplexConjugate SchwartzMap FourierTransform ContDiff ENat InnerProductSpace
namespace XuGap

def pauliSlot (x : SpinSlot) : Fin 4 → ℂ :=
  if x.1 = x.2 then
    if x.1 = 0 then ![1,0,0,1] else ![1,0,0,-1]
  else if x.1 = 0 then ![0,1,-Complex.I,0] else ![0,1,Complex.I,0]

theorem pauliSlot_metric (x y : SpinSlot) :
    pauliSlot x 0 * pauliSlot y 0 - pauliSlot x 1 * pauliSlot y 1 -
      pauliSlot x 2 * pauliSlot y 2 - pauliSlot x 3 * pauliSlot y 3 =
        2 * spinMetric x y := by
  obtain ⟨i,j⟩ := x
  obtain ⟨k,l⟩ := y
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    simp [pauliSlot,spinMetric,spinEps,Complex.I_mul_I] <;> ring

variable {Y : Type*} [AddCommGroup Y] [Module ℂ Y]

def readTwo (B : SpinSlot → SpinSlot → Y) (μ ν : Fin 4) :=
  pauliRead μ (fun x => pauliRead ν (B x))

def starTwo (B : SpinSlot → SpinSlot → Y) (x y : SpinSlot) :=
  Complex.I • B (x.1,y.2) (y.1,x.2)

theorem hookStar_read (B : Tensor3 Y) (z : SpinSlot) (μ ν : Fin 4) :
    readTwo (fun x y => hookStar Complex.I B x y z) μ ν =
      readTwo (starTwo (fun x y => B x y z)) μ ν := rfl

/- For orientation ε₀₁₂₃ = 1. Antisymmetrize an unrestricted table
before taking the star. All six signs are fixed by this computation. -/
set_option maxHeartbeats 2200000 in
theorem starTwo_components (F : SpinSlot → SpinSlot → Y) :
    let B := fun x y => F x y - F y x
    readTwo (starTwo B) 0 1 = readTwo B 2 3 ∧
    readTwo (starTwo B) 0 2 = readTwo B 3 1 ∧
    readTwo (starTwo B) 0 3 = readTwo B 1 2 ∧
    readTwo (starTwo B) 2 3 = -readTwo B 0 1 ∧
    readTwo (starTwo B) 3 1 = -readTwo B 0 2 ∧
    readTwo (starTwo B) 1 2 = -readTwo B 0 3 := by
  dsimp only
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;>
    simp [readTwo,pauliRead,starTwo,smul_add,smul_sub,smul_smul,
      div_mul_eq_mul_div,mul_div_assoc',mul_left_comm Complex.I (2:ℂ)⁻¹,Complex.I_mul_I] <;> module

#print axioms XuGap.pauliSlot_metric
#print axioms XuGap.hookStar_read
#print axioms XuGap.starTwo_components

end XuGap
