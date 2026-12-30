import XuGap.WardGramRank

/-!
# A resolvent requiring only positive definite linear solves

The fourth moment of the ordinary resolvent filter can be bounded
without choosing a spectral ordering, even on singular backgrounds.
-/

noncomputable section
open scoped Matrix BigOperators
namespace XuGap.WardGram

variable {I : Type*} [Fintype I] [DecidableEq I] (A : Matrix I I ℂ)
    (t : ℝ)

def resolvent :=
  ((t^2:ℝ):ℂ) • (smooth A 1 t)⁻¹

theorem resolvent_eq :
    resolvent A t = ((t^2:ℝ):ℂ) • (Aᴴ * A + ((t^2:ℝ):ℂ) • (1 : Matrix I I ℂ))⁻¹ := by
  simp [resolvent,smooth]

theorem resolvent_frame (ht : 0 < t) :
    resolvent A t * frame A =
      frame A * Matrix.diagonal (fun i => (fraction A 1 t i : ℂ)) := by
  let M := smooth A 1 t
  let D := Matrix.diagonal fun i => (fraction A 1 t i : ℂ)
  have he : M * (frame A * D) = ((t^2:ℝ):ℂ) • frame A := by
    rw [← Matrix.mul_assoc]
    unfold M D
    rw [smooth_frame,Matrix.mul_assoc,Matrix.diagonal_mul_diagonal]
    have hr : (fun i => (band A 1 t i : ℂ) * (fraction A 1 t i : ℂ)) =
        (fun _ : I => ((t^2:ℝ):ℂ)) := by
      funext i
      rw [← Complex.ofReal_mul,fraction,mul_div_cancel₀ _ (band_pos _ _ _ ht i).ne']
    rw [hr, show (fun _ : I => ((t^2:ℝ):ℂ)) =
      ((t^2:ℝ):ℂ) • (fun _ : I => (1:ℂ)) from by ext; simp,
      Matrix.diagonal_smul,Matrix.diagonal_one,Matrix.mul_smul,Matrix.mul_one]
  have hi := congrArg (M⁻¹ * ·) he
  change M⁻¹ * (M * (frame A * D)) = M⁻¹ * (((t^2:ℝ):ℂ) • frame A) at hi
  rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul M
    (isUnit_iff_ne_zero.mpr (smooth_det A 1 t ht)),Matrix.one_mul,mul_smul_comm] at hi
  rw [resolvent,smul_mul_assoc]
  exact hi.symm

#print axioms XuGap.WardGram.resolvent
#print axioms XuGap.WardGram.resolvent_eq
#print axioms XuGap.WardGram.resolvent_frame

end XuGap.WardGram
