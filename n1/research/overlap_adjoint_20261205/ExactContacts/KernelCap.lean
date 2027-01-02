import ExactContacts.ContractionDet
import ExactContacts.DeflateMass

/-!
# Replacing the zero eigenvalues by one preserves contractivity
-/

noncomputable section
open Filter Topology Matrix Module
open scoped ComplexConjugate
namespace ExactContacts.Marked

variable {I : Type} [Fintype I] [DecidableEq I] {D : Matrix I I ℂ}

def Balanced (D : Matrix I I ℂ) := star D * (1-D) + star (1-D) * D = 0

variable (w : Balanced D)
include w

theorem Balanced.square : 1 - Dᴴ * D = (1-D)ᴴ * (1-D) := by
  rw [← Matrix.star_eq_conjTranspose,← Matrix.star_eq_conjTranspose]
  unfold Balanced at w
  rw [star_sub,star_one] at w ⊢
  simp only [Matrix.mul_sub,Matrix.sub_mul,mul_one,one_mul] at w ⊢
  linear_combination (norm:=abel) w

theorem Balanced.bound : ‖D.det‖ ≤ 1 := projected_bound w.square

theorem Balanced.unshifted :
    star (D + zeroProjection D) * (1 - (D + zeroProjection D)) =
      star D * (1-D) := by
  have a : star (zeroProjection D) = zeroProjection D := projection_star _
  have e : star D * zeroProjection D = 0 := by
    simpa only [Matrix.star_mul,a,star_zero] using congrArg star (kills_left w)
  simp only [star_add,a,Matrix.add_mul,Matrix.mul_sub,Matrix.mul_add,mul_one,e,projection_sq,
    kills_left w,zero_add,add_zero,sub_self]
  abel

theorem Balanced.lift : Balanced (D + zeroProjection D) := by
  have b := congrArg star w.unshifted
  simp only [Matrix.star_mul,star_star] at b
  rw [Balanced,w.unshifted,b]
  exact w

end ExactContacts.Marked
