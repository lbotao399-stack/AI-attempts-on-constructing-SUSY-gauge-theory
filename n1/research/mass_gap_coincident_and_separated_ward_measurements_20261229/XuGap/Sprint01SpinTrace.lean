import XuGap.Sprint01SinkOrder

/-!
# The sink-probe trace in the original Weyl basis

A matrix unit has its row at the sink and its column at the probe.
The probe coefficient is transposed, never conjugated. The chiral
selection follows from the pinned charge and all four gamma matrices.
-/
noncomputable section
namespace XuGap.Sprint01
open Finset
open scoped Matrix
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure

abbrev SpinMatrix := Matrix (Fin 4) (Fin 4) ℂ

def spinSign (i : Fin 4) : ℤ := if i.val < 2 then 1 else -1

def Shape (s : ℤ) (A : SpinMatrix) := ∀ i j, A i j ≠ 0 → spinSign i = s * spinSign j

theorem Shape.mul {s t : ℤ} {A B : SpinMatrix} (ha : Shape s A) (hb : Shape t B) :
    Shape (s*t) (A*B) := by
  intro i j h
  by_contra hn
  apply h
  rw [Matrix.mul_apply]
  apply sum_eq_zero
  intro k _
  by_cases h₁ : A i k = 0
  · rw [h₁, zero_mul]
  by_cases h₂ : B k j = 0
  · rw [h₂, mul_zero]
  exact (hn (by rw [ha i k h₁, hb k j h₂, mul_assoc])).elim

theorem shapeCharge : Shape 1 chargeSpin := by
  rw [charge_entries]
  intro i j
  fin_cases i <;> fin_cases j <;> norm_num [spinSign]

theorem shapeGamma (μ : Fin 4) : Shape (-1) (gammaSpin μ) := by
  intro i j
  fin_cases μ <;> fin_cases i <;> fin_cases j <;> norm_num [gammaSpin, spinSign]

theorem shapeSecond : Shape (-1) (chargeSpin * gammaSpin 3) := by
  simpa using shapeCharge.mul (shapeGamma 3)

theorem shapeBivector (μ ν : Fin 4) : Shape 1 (gammaSpin μ * gammaSpin ν) := by
  simpa using (shapeGamma μ).mul (shapeGamma ν)

theorem shapeSuper (μ ν ρ : Fin 4) : Shape (-1) (gammaSpin μ * gammaSpin ν * gammaSpin ρ) := by
  simpa using (shapeBivector μ ν).mul (shapeGamma ρ)

def traceFactor (T S H : SpinMatrix) (i w : Fin 4) :=
  ∑ a, ∑ b, T a b * (S b i * H a w)

def spinEntry (i w : Fin 4) (z : ℂ) : SpinMatrix :=
  fun a b => if a = i ∧ b = w then z else 0

theorem traceUnit (T S H : SpinMatrix) (i w : Fin 4) (z : ℂ) :
    Matrix.trace (T * (S * spinEntry i w z * Hᵀ)) = traceFactor T S H i w * z := by
  have h (a b : Fin 4) : (S * spinEntry i w z * Hᵀ) b a = S b i * H a w * z := by
    simp only [Matrix.mul_apply, spinEntry, Matrix.transpose_apply]
    simp [ite_and, mul_ite, ite_mul]
    ring
  rw [Matrix.trace, traceFactor, Finset.sum_mul]
  apply sum_congr rfl
  intro a _
  rw [Matrix.diag_apply, Matrix.mul_apply, Finset.sum_mul]
  exact sum_congr rfl fun b _ => by rw [h]; ring

theorem traceParity {s : ℤ} {T S H : SpinMatrix} (ht : Shape s T)
    (hs : Shape s S) (hh : Shape 1 H) (i w : Fin 4) (sign : s = 1 ∨ s = -1)
    (hne : traceFactor T S H i w ≠ 0) : spinSign w = spinSign i := by
  by_contra h
  apply hne
  unfold traceFactor
  apply sum_eq_zero
  intro a _
  apply sum_eq_zero
  intro b _
  by_cases h₁ : T a b = 0
  · rw [h₁, zero_mul]
  by_cases h₂ : S b i = 0
  · rw [h₂, zero_mul, mul_zero]
  by_cases h₃ : H a w = 0
  · rw [h₃, mul_zero, mul_zero]
  have ha := ht a b h₁
  rw [hs b i h₂, hh a w h₃] at ha
  rcases sign with rfl | rfl <;> simp only [one_mul, neg_mul, neg_neg] at ha <;> contradiction

end XuGap.Sprint01
end

#print axioms XuGap.Sprint01.spinSign
#print axioms XuGap.Sprint01.Shape
#print axioms XuGap.Sprint01.Shape.mul
#print axioms XuGap.Sprint01.shapeCharge
#print axioms XuGap.Sprint01.shapeGamma
#print axioms XuGap.Sprint01.shapeSecond
#print axioms XuGap.Sprint01.shapeBivector
#print axioms XuGap.Sprint01.shapeSuper
#print axioms XuGap.Sprint01.traceFactor
#print axioms XuGap.Sprint01.spinEntry
#print axioms XuGap.Sprint01.traceUnit
#print axioms XuGap.Sprint01.traceParity
#print axioms XuGap.Sprint01.SpinMatrix
