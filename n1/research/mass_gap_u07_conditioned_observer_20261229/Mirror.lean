import PairObserver.Size
import VacuumRank.Condition

/-! The massive identity for inverse rows on an occupied block. -/
noncomputable section
namespace PairObserver
open scoped BigOperators Matrix
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Matrix
open scoped Matrix.L2OpNorm
variable {ι α γ : Type} [Fintype ι] [Fintype α] [Fintype γ]
open VacuumRank
variable {K : Matrix ι ι ℂ} {U : Matrix α ι ℂ} {J : Matrix α α ℂ}
  {m : ℝ}


def response (K : Matrix ι ι ℂ) (U : Matrix α ι ℂ) (J : Matrix α α ℂ) :=
  J * U * K

theorem real_size (X : Matrix α α ℂ) (Z : Matrix α ι ℂ)
    (h : X + Xᴴ = (2 * (m:ℂ)) • (Z * Zᴴ)) :
    (trace X).re = m * size Z := by
  have v := congrArg (fun T => (trace T).re) h
  simp only [trace_add, trace_conjTranspose, Complex.star_def, Complex.add_re,
    Complex.conj_re, trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat] at v
  unfold size
  linarith

variable [DecidableEq α]

theorem inverse_mirror (h : J * gram K U = 1)
    (r : K + Kᴴ = (2 * (m:ℂ)) • (K * Kᴴ)) :
    J + Jᴴ = (2 * (m:ℂ)) • (response K U J * (response K U J)ᴴ) := by
  have a := apply_mirror K U _ r
  change gram K U + (gram K U)ᴴ = _ at a
  have b := congrArg (fun X => J * X * Jᴴ) a
  dsimp only at b
  have c : (gram K U)ᴴ * Jᴴ = 1 := by
    rw [← conjTranspose_mul, h, conjTranspose_one]
  rw [Matrix.mul_add, Matrix.add_mul, h, Matrix.one_mul,
    Matrix.mul_assoc J (gram K U)ᴴ, c, Matrix.mul_one, add_comm] at b
  simpa only [response, Matrix.mul_smul, Matrix.smul_mul, conjTranspose_mul,
    Matrix.mul_assoc] using b

theorem masked (V : Matrix α (Fin 2) ℂ) (h : J * gram K U = 1)
    (r : K + Kᴴ = (2 * (m:ℂ)) • (K * Kᴴ)) :
    (trace (Vᴴ * J * V)).re = m * size (Vᴴ * response K U J) := by
  apply real_size
  have b := congrArg (fun X => Vᴴ * X * V) (inverse_mirror h r)
  simpa only [Matrix.mul_add, Matrix.add_mul, conjTranspose_mul,
    conjTranspose_conjTranspose, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc] using b

variable [DecidableEq ι]

omit [DecidableEq α] in
theorem occupied (K : Matrix ι ι ℂ) (U : Matrix α ι ℂ) (J : Matrix α α ℂ) :
    conditioned K U J = K * (1 - Uᴴ * response K U J) := by
  rw [condition_formula, Matrix.mul_sub, Matrix.mul_one]
  simp only [response, Matrix.mul_assoc]

theorem add_mirror (V : Matrix (Fin 2) ι ℂ) (h : J * gram K U = 1)
    (r : K + Kᴴ = (2 * (m:ℂ)) • (K * Kᴴ)) :
    (trace (gram (conditioned K U J) V)).re = m * size (V * conditioned K U J) :=
  real_size _ _ (apply_mirror _ V _ (conditional_mirror _ _ _ h r))

#print axioms PairObserver.response
#print axioms PairObserver.real_size
#print axioms PairObserver.inverse_mirror
#print axioms PairObserver.masked
#print axioms PairObserver.occupied
#print axioms PairObserver.add_mirror

end PairObserver
end
