import XuGap.SourceBracket

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Finset XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.OriginalMeasure.Occupied

/-!
# A finite algebraic rotation

An invariant linear functional kills all nonzero commutator weights.
Splitting each factor into its two eigenvectors implements the rotation
without exponentiating a matrix or dividing by a vacuum coefficient.
-/

variable {R : Type} [Ring R] [Algebra ℂ R]

def Level (G A : R) (j : ℤ) : Prop :=
  bracket G A = ((2:ℂ) * j) • A

theorem level_zero (G : R) : Level G 1 0 := by
  simp [Level,bracket]

theorem level_mul {G A B : R} {j k : ℤ} (ha : Level G A j) (hb : Level G B k) :
    Level G (A * B) (j+k) := by
  rw [Level,bracket_mul,ha,hb,Algebra.smul_mul_assoc,Algebra.mul_smul_comm,
    ← add_smul,Int.cast_add,mul_add]

structure Rotating (G P Q : R) : Prop where
  forward : bracket G P = (2:ℂ) • Q
  backward : bracket G Q = (2:ℂ) • P

theorem Rotating.up {G P Q : R} (r : Rotating G P Q) : Level G (P+Q) 1 := by
  rw [Level,bracket_add,r.forward,r.backward,Int.cast_one,mul_one,smul_add,add_comm]

theorem Rotating.down {G P Q : R} (r : Rotating G P Q) : Level G (P-Q) (-1) := by
  rw [Level,bracket_sub,r.forward,r.backward,Int.cast_neg,Int.cast_one,
    mul_neg_one,neg_smul,smul_sub,neg_sub]

theorem level_vanish (F : R →ₗ[ℂ] ℂ) (G : R)
    (hF : ∀ T, F (bracket G T) = 0) {A : R} {j : ℤ} (ha : Level G A j) (hj : j ≠ 0) :
    F A = 0 := by
  have h := hF A
  rw [ha,map_smul,smul_eq_mul] at h
  exact (mul_eq_zero.mp h).resolve_left (mul_ne_zero (by norm_num) (Int.cast_ne_zero.mpr hj))

theorem phase_up (j : ℤ) : Complex.I ^ (j+1) = Complex.I ^ j * Complex.I :=
  zpow_add_one₀ Complex.I_ne_zero _

theorem phase_down (j : ℤ) : Complex.I ^ (j+(-1)) = -(Complex.I ^ j * Complex.I) := by
  rw [zpow_add₀ Complex.I_ne_zero,zpow_neg,zpow_one,Complex.inv_I,mul_neg]

#print axioms XuGap.OriginalMeasure.Occupied.level_zero
#print axioms XuGap.OriginalMeasure.Occupied.level_mul
#print axioms XuGap.OriginalMeasure.Occupied.Rotating.up
#print axioms XuGap.OriginalMeasure.Occupied.Rotating.down
#print axioms XuGap.OriginalMeasure.Occupied.level_vanish
#print axioms XuGap.OriginalMeasure.Occupied.phase_up
#print axioms XuGap.OriginalMeasure.Occupied.phase_down

end XuGap.OriginalMeasure.Occupied
