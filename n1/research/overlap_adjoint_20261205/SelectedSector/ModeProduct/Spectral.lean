import PowerTrace.Events

/-! In the eigenbasis the charge pairs only equal eigenvalues. Consequently every scalar function of the spectrum preserves the transpose identity, even at multiple eigenvalues. -/
namespace XuGap.ModeProduct
noncomputable section
open scoped BigOperators

section
open Matrix
open scoped Matrix Matrix.Norms.L2Operator
open PowerTrace (along det_along norm_along)
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable (V : Matrix.unitaryGroup ι ℂ) (d : ι → ℝ) (C : Matrix ι ι ℂ)
local notation "U" => V.val
local notation "D" => Matrix.diagonal (fun i => (d i : ℂ))

theorem transport :
    (along V d)ᵀ * C = C * along V d ↔ D * (Uᵀ * C * U) = (Uᵀ * C * U) * D := by
  have e : along V d * U = U * D := by
    change (U*D*star U)*U = U*D
    rw [mul_assoc,V.property.1,mul_one]
  have a : Uᵀ * (along V d)ᵀ = D * Uᵀ := by
    rw [← Matrix.transpose_mul,e,Matrix.transpose_mul,Matrix.diagonal_transpose]
  constructor
  · intro t
    rw [← mul_assoc,← mul_assoc,← a,mul_assoc _ (along V d)ᵀ,t,
      mul_assoc,mul_assoc,mul_assoc,e,mul_assoc]
  · intro t
    have b : Uᵀ * ((along V d)ᵀ*C) * U = Uᵀ * (C*along V d) * U := by
      rw [← mul_assoc,a,mul_assoc D,mul_assoc D,t,← mul_assoc Uᵀ C,
        mul_assoc (Uᵀ*C),mul_assoc (Uᵀ*C),e]
    have recover (M : Matrix ι ι ℂ) : (star U)ᵀ * (Uᵀ * M * U) * star U = M := by
      rw [← mul_assoc,← mul_assoc,← Matrix.transpose_mul,V.property.2,Matrix.transpose_one,
        one_mul,mul_assoc,V.property.2,mul_one]
    exact (recover _).symm.trans ((congrArg (fun M => (star U)ᵀ*M*star U) b).trans (recover _))

theorem functional (a : (along V d)ᵀ * C = C * along V d) (f : ℝ → ℝ) :
    (along V (fun i => f (d i)))ᵀ * C = C * along V (fun i => f (d i)) := by
  apply (transport _ _ _).mpr
  have e := (transport _ _ _).mp a
  ext i k
  have b := congrArg (fun M => M i k) e
  simp only [Matrix.diagonal_mul,Matrix.mul_diagonal] at b ⊢
  by_cases z : (Uᵀ*C*U) i k = 0
  · rw [z,mul_zero,zero_mul]
  have u : d i = d k := Complex.ofReal_injective (mul_right_cancel₀ z
    (b.trans (mul_comm _ _)))
  rw [u,mul_comm]

end

/-! The Euclidean singular values enter through the Hermitian Gram matrix. All scalar functions are evaluated in this one basis. -/
section
open Matrix
open scoped Matrix Matrix.Norms.L2Operator
open PowerTrace (along det_along norm_along)
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable (A : Matrix ι ι ℂ)
local notation "L" => star A * A

omit [DecidableEq ι] in
theorem hermitian : (L).IsHermitian := Matrix.isHermitian_conjTranspose_mul_self A

def spectrum := (hermitian A).eigenvalues

def frame := (hermitian A).eigenvectorUnitary

theorem diagonalize : L = along (frame A) (spectrum A) := (hermitian A).spectral_theorem

open scoped ComplexOrder in
theorem nonnegative (i : ι) : 0 ≤ spectrum A i :=
  (Matrix.posSemidef_conjTranspose_mul_self A).eigenvalues_nonneg i

theorem interval [Nonempty ι] (a : ‖A‖ ≤ 1) (i : ι) : spectrum A i ≤ 1 := by
  refine (le_abs_self _).trans
    ((ActualU1PolarityConvergenceU01.eigen_abs_le_norm _ (hermitian A) i).trans ?_)
  rw [CStarRing.norm_star_mul_self]
  exact mul_le_one₀ a (norm_nonneg _) a

theorem evaluate (f : ℝ → ℝ) :
    cfc f L = along (frame A) (fun i => f (spectrum A i)) := (hermitian A).cfc_eq f

theorem commute (a : Commute (star A) A) (f : ℝ → ℝ) :
    Commute (cfc f L) A :=
  (hermitian A).isSelfAdjoint.commute_cfc (a.mul_left (Commute.refl _)) f

theorem bilinear (a : Commute (star A) A) (C : Matrix ι ι ℂ)
    (u : star C*C=1) (t : Aᵀ*C=C*A) (f : ℝ → ℝ) :
    (cfc f L)ᵀ*C=C*cfc f L := by
  rw [evaluate]
  refine functional _ _ _ ?_ f
  rw [← diagonalize]
  exact PowerTrace.bilinear_product C (PowerTrace.bilinear_star C u t) t a

end

end
end XuGap.ModeProduct
#print axioms XuGap.ModeProduct.transport
#print axioms XuGap.ModeProduct.functional
#print axioms XuGap.ModeProduct.hermitian
#print axioms XuGap.ModeProduct.spectrum
#print axioms XuGap.ModeProduct.frame
#print axioms XuGap.ModeProduct.diagonalize
#print axioms XuGap.ModeProduct.nonnegative
#print axioms XuGap.ModeProduct.interval
#print axioms XuGap.ModeProduct.evaluate
#print axioms XuGap.ModeProduct.commute
#print axioms XuGap.ModeProduct.bilinear
