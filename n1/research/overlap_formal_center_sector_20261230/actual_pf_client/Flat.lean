import Unique

/-! Flatten the lattice order first by site, then spin, then color.
The singleton multiplicity slot of the port is suppressed. -/
set_option autoImplicit false
noncomputable section
open scoped Matrix
open Majorana1655
namespace Actual1655
abbrev Spin := Matrix (Fin 4) (Fin 4) ℂ
abbrev Colour := Matrix (Fin 3) (Fin 3) ℂ
abbrev Slots (v : ℕ) := Fin (12*v)
abbrev Folded (v : ℕ) := Matrix (Slots v) (Slots v) ℂ
variable {v : ℕ}

def spinOf (i : Slots v) : Fin 4 := ⟨i.val % 12 / 3, by omega⟩
def colorOf (i : Slots v) : Fin 3 := ⟨i.val % 3, by omega⟩

def flatK (v : ℕ) (J : Spin) (P : Colour) : Folded v :=
  Matrix.of fun i j => if i.val / 12 = j.val / 12 then
    J (spinOf i) (spinOf j) * P (colorOf i) (colorOf j) else 0

def flatGamma (v : ℕ) (G : Spin) : Folded v :=
  Matrix.diagonal (fun i => G (spinOf i) (spinOf i))

variable {J G : Spin} {P : Colour}

theorem flat_skew (v : ℕ) (j : Jᵀ = -J) (p : Pᵀ = P) :
    (flatK v J P)ᵀ = -flatK v J P := by
  ext x y
  have h : J (spinOf y) (spinOf x) = -J (spinOf x) (spinOf y) := Matrix.ext_iff.mpr j (spinOf x) (spinOf y)
  have k : P (colorOf y) (colorOf x) = P (colorOf x) (colorOf y) := Matrix.ext_iff.mpr p (colorOf x) (colorOf y)
  simp only [Matrix.transpose_apply,Matrix.neg_apply,flatK,Matrix.of_apply,h,k,neg_mul]
  by_cases e : x.val / 12 = y.val / 12
  · simp [e]
  · simp [e,Ne.symm e]

theorem flat_real (v : ℕ) (j : chargeCC J = J) (p : chargeCC P = P) :
    chargeCC (flatK v J P) = flatK v J P := by
  ext x y
  have h : starRingEnd ℂ (J (spinOf x) (spinOf y)) = J (spinOf x) (spinOf y) :=
    Matrix.ext_iff.mpr j (spinOf x) (spinOf y)
  have k : starRingEnd ℂ (P (colorOf x) (colorOf y)) = P (colorOf x) (colorOf y) :=
    Matrix.ext_iff.mpr p (colorOf x) (colorOf y)
  simp only [chargeCC,Matrix.map_apply,flatK,Matrix.of_apply]
  split <;> simp only [map_mul,h,k,map_zero]

theorem flat_grade (v : ℕ) (P : Colour)
    (h : ∀ a b, G a a * J a b = J a b * G b b) :
    (flatGamma v G)ᵀ * flatK v J P = flatK v J P * flatGamma v G := by
  rw [flatGamma,Matrix.diagonal_transpose]
  ext x y
  rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
  simp only [flatK,Matrix.of_apply]
  split
  · rw [← mul_assoc,h,mul_right_comm]
  · simp

theorem flat_square (v : ℕ) (sq : ∀ a, G a a * G a a = 1) :
    flatGamma v G * flatGamma v G = 1 := by
  rw [flatGamma,Matrix.diagonal_mul_diagonal]
  simp only [sq,Matrix.diagonal_one]

theorem flat_entry (J G : Spin) (P : Colour) (x y : Slots v) :
    majoranaCharge (flatK v J P) (flatGamma v G) x y =
      if x.val / 12 = y.val / 12 then
        (-(J (spinOf x) (spinOf y) * G (spinOf y) (spinOf y))) *
         P (colorOf x) (colorOf y) else 0 := by
  rw [majoranaCharge,Matrix.neg_apply,flatGamma,Matrix.mul_diagonal,flatK,Matrix.of_apply]
  split
  · ring
  · simp

/-- With these finite spin and color facts, the only remaining matrix
obligation on the supplied Wilson polarity is its transpose intertwiner. -/
theorem flat_physical (j : Jᵀ = -J) (p : Pᵀ = P)
    (g : ∀ a b, G a a * J a b = J a b * G b b) (sq : ∀ a, G a a * G a a = 1)
    (U : Slots v → FockOp (Slots v)) (Q : Folded v → FockOp (Slots v))
    (hu : IsPut U) (hq : IsCoupling U Q) (S : Folded v)
    (s : Sᵀ * flatK v J P = flatK v J P * S)
    (m : ℂ) (left : Bool) (d : ℕ) (rs : List (Slots v → ℂ)) (xs : List (Slots v))
    (h : increasing xs) (size : xs.length = 2*d + rs.length) :
    insertRows U left (raw Q (chargedMass (flatK v J P) (flatGamma v G) S m)) rs xs.toFinset =
      saturation (numerator left
        (majoranaCharge (flatK v J P) (flatGamma v G) * halfDirac (flatGamma v G) S)
        (majoranaCharge (flatK v J P) (flatGamma v G)) d rs xs)
        (fun a => diffs (d-a) (powers m) a) :=
  raw_physical U Q hu hq (flat_skew v j p) (flat_grade v P g) s
    (flat_square v sq) m left d rs xs h size

#print axioms flat_skew
#print axioms flat_real
#print axioms flat_grade
#print axioms flat_square
#print axioms flat_entry
#print axioms flat_physical
end Actual1655
