import Mathlib

/-!
# Determinant of a contraction in the finite coefficient space
-/

noncomputable section
open Filter Topology Matrix Module
open scoped ComplexConjugate
namespace ExactContacts.Marked

variable {I : Type} [Fintype I] [DecidableEq I] {D : Matrix I I ℂ}

open scoped ComplexOrder InnerProductSpace

theorem eigen_upper (h : D.PosSemidef) (k : (1-D).PosSemidef) (i : I) :
    h.1.eigenvalues i ≤ 1 := by
  let v := h.1.eigenvectorBasis i
  let x := (WithLp.equiv 2 (I → ℂ)) v
  have d : star x ⬝ᵥ x = 1 := by
    rw [dotProduct_comm,← EuclideanSpace.inner_eq_star_dotProduct v v,
      inner_self_eq_norm_sq_to_K]
    simp only [v,OrthonormalBasis.norm_eq_one,one_pow,map_one]
  have a := k.re_dotProduct_nonneg x
  have g : D *ᵥ x = h.1.eigenvalues i • x := h.1.mulVec_eigenvectorBasis i
  rw [Matrix.sub_mulVec,Matrix.one_mulVec,g,dotProduct_sub,dotProduct_smul,d,
    Complex.real_smul,mul_one] at a
  change 0 ≤ Complex.re (1-(↑(h.1.eigenvalues i):ℂ)) at a
  rwa [Complex.sub_re,Complex.one_re,Complex.ofReal_re,sub_nonneg] at a

theorem det_bound (h : D.PosSemidef) (k : (1-D).PosSemidef) : ‖D.det‖ ≤ 1 := by
  rw [h.1.det_eq_prod_eigenvalues,norm_prod]
  refine Finset.prod_le_one (fun _ _ => norm_nonneg _) fun i _ => ?_
  rw [RCLike.norm_ofReal,abs_of_nonneg (h.eigenvalues_nonneg i)]
  exact eigen_upper h k i

theorem projected_bound {T : Matrix I I ℂ} (e : 1 - Dᴴ * D = Tᴴ * T) : ‖D.det‖ ≤ 1 := by
  have b := det_bound (Matrix.posSemidef_conjTranspose_mul_self D)
    (e.symm ▸ Matrix.posSemidef_conjTranspose_mul_self T)
  rw [Matrix.det_mul,Matrix.det_conjTranspose,norm_mul,norm_star] at b
  nlinarith

end ExactContacts.Marked
