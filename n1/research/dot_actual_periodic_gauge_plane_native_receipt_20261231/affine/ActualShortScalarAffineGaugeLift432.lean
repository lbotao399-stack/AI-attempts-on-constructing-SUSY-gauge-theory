import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Tactic

/-! Exact discrete local affine gradient and curl section on the
literal four lifted coordinate axes; apply only after the actual short
read graph admits a consistent physical vertex lift. One color at a
time. This is a source-only scalar-reset leaf. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Matrix
open scoped BigOperators
abbrev ActualAffineAxis432 := Fin 4
abbrev ActualAffineLift432 := ActualAffineAxis432 → ℝ

def actualAffineStep432 (μ : ActualAffineAxis432) : ActualAffineLift432 := Pi.single μ 1

def actualScalarAffineRead432 (c : ActualAffineLift432)
    (M : Matrix ActualAffineAxis432 ActualAffineAxis432 ℝ)
    (v : ActualAffineLift432) (μ : ActualAffineAxis432) : ℝ :=
  c μ + ∑ ν,M μ ν*v ν

def actualScalarAffinePotential432 (c : ActualAffineLift432)
    (M : Matrix ActualAffineAxis432 ActualAffineAxis432 ℝ)
    (v : ActualAffineLift432) : ℝ :=
  (∑ μ,(c μ-M μ μ/2)*v μ) + (1/2)*(∑ μ,∑ ν,M μ ν*v μ*v ν)

/-- A zero-curl affine stored positive-link field is exactly a lifted
site gradient, including the diagonal half-step correction. -/
theorem actualScalarAffineGradient432 (c : ActualAffineLift432)
    (M : Matrix ActualAffineAxis432 ActualAffineAxis432 ℝ)
    (hSym : ∀ μ ν,M μ ν=M ν μ) (v : ActualAffineLift432) (μ : ActualAffineAxis432) :
    actualScalarAffinePotential432 c M (v+actualAffineStep432 μ)-
      actualScalarAffinePotential432 c M v = actualScalarAffineRead432 c M v μ := by
  fin_cases μ <;>
    simp [actualScalarAffinePotential432,actualScalarAffineRead432,actualAffineStep432,
      Fin.sum_univ_succ,Pi.single_apply,Pi.add_apply] <;>
    simp only [hSym 1 0,hSym 2 0,hSym 3 0,hSym 2 1,hSym 3 1,hSym 3 2] <;> ring

/-- Curvature of actual affine linearized positively oriented elementary
face: difference of the two slope entries, no continuum approximation. -/
theorem actualScalarAffineFaceCurl432 (c : ActualAffineLift432)
    (M : Matrix ActualAffineAxis432 ActualAffineAxis432 ℝ)
    (v : ActualAffineLift432) (μ ν : ActualAffineAxis432) :
    actualScalarAffineRead432 c M v μ+
      actualScalarAffineRead432 c M (v+actualAffineStep432 μ) ν-
      actualScalarAffineRead432 c M (v+actualAffineStep432 ν) μ-
      actualScalarAffineRead432 c M v ν = M ν μ-M μ ν := by
  classical
  have hrow (i j : ActualAffineAxis432) :
      (∑ k,M i k*(v+actualAffineStep432 j) k)=(∑ k,M i k*v k)+M i j := by
    simp only [actualAffineStep432,Pi.add_apply,mul_add,Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hk
      simp [Pi.single_apply,hk]
    · simp
  simp only [actualScalarAffineRead432,hrow]
  ring

def actualScalarAffineCurlSection432
    (F : Matrix ActualAffineAxis432 ActualAffineAxis432 ℝ) :=
  fun μ ν => -F μ ν/2

theorem actualScalarAffineCurlSectionRightInverse432
    (F : Matrix ActualAffineAxis432 ActualAffineAxis432 ℝ)
    (hSkew : ∀ μ ν,F ν μ= -F μ ν) (μ ν : ActualAffineAxis432) :
    actualScalarAffineCurlSection432 F ν μ-actualScalarAffineCurlSection432 F μ ν=F μ ν := by
  unfold actualScalarAffineCurlSection432
  rw [hSkew μ ν]
  ring

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualScalarAffineGradient432
#print axioms Step17Source.Occupied.Marked.actualScalarAffineFaceCurl432
#print axioms Step17Source.Occupied.Marked.actualScalarAffineCurlSectionRightInverse432
