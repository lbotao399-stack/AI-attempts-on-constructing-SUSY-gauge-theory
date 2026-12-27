import XuGap.CurlBound

/-!
# Recovering the symmetric three-spinor from four polarizations
-/
noncomputable section
open MeasureTheory Real Filter Topology
open scoped ComplexConjugate SchwartzMap FourierTransform ContDiff ENat InnerProductSpace
namespace XuGap

abbrev ThreeSpin (Y : Type*) := Fin 2 → Fin 2 → Fin 2 → Y
abbrev SpinSlot := Fin 2 × Fin 2
abbrev Tensor3 (Y : Type*) := SpinSlot → SpinSlot → SpinSlot → Y

variable {Y : Type*} [AddCommGroup Y] [Module ℂ Y]

def symThree (M : ThreeSpin Y) (i j k : Fin 2) : Y :=
  (1/6:ℂ) • (M i j k + M j k i + M k i j + M i k j + M k j i + M j i k)

theorem symThree_swap (M : ThreeSpin Y) (i j k : Fin 2) :
    symThree M i j k = symThree M j i k := by
  unfold symThree
  congr 1
  abel

theorem symThree_cycle (M : ThreeSpin Y) (i j k : Fin 2) :
    symThree M i j k = symThree M j k i := by
  unfold symThree
  congr 1
  abel

def spinCube (M : ThreeSpin Y) (z : WeylPair) :=
  ∑ i, ∑ j, ∑ k, (z i * z j * z k) • M i j k

theorem spinCube_sym (M : ThreeSpin Y) (z : WeylPair) :
    spinCube (symThree M) z = spinCube M z := by
  simp only [spinCube,symThree,Fin.sum_univ_two]
  module

theorem symThree_zero (M : ThreeSpin Y) (h : ∀ z, spinCube M z = 0) :
    ∀ i j k, symThree M i j k = 0 := by
  have f := h ![1,0]
  have g := h ![0,1]
  have p := h ![1,1]
  have q := h ![1,-1]
  simp [spinCube,Fin.sum_univ_two] at f g p q
  have u : M 0 0 1 + M 0 1 0 + M 1 0 0 = 0 := by
    linear_combination (norm := module) (1/2:ℂ) • p - (1/2:ℂ) • q - g
  have v : M 0 1 1 + M 1 0 1 + M 1 1 0 = 0 := by
    linear_combination (norm := module) (1/2:ℂ) • p + (1/2:ℂ) • q - f
  intro i j k
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [symThree]
  · linear_combination (norm := module) f
  · linear_combination (norm := module) (1/3:ℂ) • u
  · linear_combination (norm := module) (1/3:ℂ) • u
  · linear_combination (norm := module) (1/3:ℂ) • v
  · linear_combination (norm := module) (1/3:ℂ) • u
  · linear_combination (norm := module) (1/3:ℂ) • v
  · linear_combination (norm := module) (1/3:ℂ) • v
  · linear_combination (norm := module) g

theorem spinCube_map {Z : Type*} [AddCommGroup Z] [Module ℂ Z] (L : Y →ₗ[ℂ] Z)
    (M : ThreeSpin Y) (z : WeylPair) :
    L (spinCube M z) = spinCube (fun i j k => L (M i j k)) z := by
  simp only [spinCube,map_sum,map_smul]

#print axioms XuGap.symThree_swap
#print axioms XuGap.symThree_cycle
#print axioms XuGap.spinCube_sym
#print axioms XuGap.symThree_zero
#print axioms XuGap.spinCube_map

end XuGap
