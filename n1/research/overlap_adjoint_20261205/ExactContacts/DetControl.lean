import ExactContacts.MassOrder
import XuGap.WardGramNorm

/-!
# Volume control by contractions and comparison with the anti-Hermitian part
-/

noncomputable section
open scoped ComplexConjugate
open Filter Topology Set Metric
namespace ExactContacts.Radial

open scoped Matrix Matrix.L2OpNorm ComplexOrder
open XuGap.WardGram
variable {I : Type} [Fintype I] [DecidableEq I] {M : Matrix I I ℂ}

theorem det_contraction (b : ‖M‖ ≤ 1) : ‖M.det‖ ≤ 1 := by
  have t := energy_contract M (1 : Matrix I I ℂ) b
  rw [mul_one] at t
  refine det_unit _ (t.trans ?_)
  simp [energy]

theorem det_op (C : ℝ) (p : 0 < C) (b : ‖M‖ ≤ C) :
    ‖M.det‖ ≤ C^Fintype.card I := by
  have e : ‖(C:ℂ)⁻¹ • M‖ ≤ 1 := by
    rw [norm_smul,norm_inv,Complex.norm_of_nonneg p.le,inv_mul_le_iff₀ p,mul_one]
    exact b
  have k := det_contraction e
  rwa [Matrix.det_smul,norm_mul,norm_pow,norm_inv,Complex.norm_of_nonneg p.le,
    inv_pow,inv_mul_le_iff₀ (by positivity),mul_one] at k

theorem anti_det (e : IsUnit M) (h : star M * M = M * star M) :
    ‖(M - star M).det‖ ≤ 2^Fintype.card I * ‖M.det‖ := by
  have s : IsUnit ((2:ℂ) • M) := by
    rw [Matrix.isUnit_iff_isUnit_det,Matrix.det_smul]
    exact (isUnit_iff_ne_zero.mpr (by norm_num : (2:ℂ) ≠ 0)).pow _ |>.mul
      ((Matrix.isUnit_iff_isUnit_det M).mp e)
  have u : ‖(M - star M).det‖ ≤ ‖((2:ℂ) • M).det‖ := by
    refine Marked.compare_square (B:=M+star M) s ?_
    simp only [←Matrix.star_eq_conjTranspose,star_add,star_sub,star_star,star_smul,
      show star (2:ℂ) = 2 by norm_num,smul_mul_assoc,mul_smul_comm,sub_mul,mul_sub,add_mul,
      mul_add,←h]
    module
  rwa [Matrix.det_smul,norm_mul,norm_pow,Complex.norm_ofNat] at u

end ExactContacts.Radial
