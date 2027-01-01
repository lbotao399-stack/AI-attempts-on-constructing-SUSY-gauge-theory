import ExactContacts.RowDifference
import ExactContacts.DetControl

/-!
# A determinant perturbation estimate in operator norm without invertibility
-/

noncomputable section
namespace ExactContacts.Sampling

open scoped Matrix Matrix.L2OpNorm
open XuGap.ActualFiniteSU2OverlapU01 ExactContacts.Marked
variable {I : Type} [Fintype I] [DecidableEq I] {A B : Matrix I I ℂ} {u r : ℝ}

theorem cap (h : ‖A‖ ≤ 1) (i : I) : RowCap (A i) := by
  have t := XuGap.WardGram.column_le Aᴴ (Pi.single i 1)
  rw [Matrix.mulVec_single_one,Matrix.l2_opNorm_conjTranspose] at t
  simp only [Matrix.transpose_apply,Matrix.conjTranspose_apply,norm_star] at t
  apply t.trans
  have b : ∑ j, ‖(Pi.single i (1:ℂ) : I → ℂ) j‖^2 = 1 := by
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
    · simp
    intro j _ a
    simp [Pi.single_eq_of_ne a]
  rw [b,mul_one]
  exact pow_le_one₀ (norm_nonneg _) h

theorem unit_change (a : ‖A‖ ≤ 1) (b : ‖B‖ ≤ 1) (e : ‖B-A‖ ≤ r) (p : 0 < r) :
    ‖B.det - A.det‖ ≤ Fintype.card I * r := by
  have d : ‖(r:ℂ)⁻¹ • (B-A)‖ ≤ 1 := by
    rw [norm_smul,norm_inv,Complex.norm_of_nonneg p.le,inv_mul_le_iff₀ p,mul_one]
    exact e
  refine matrix_change (cap a) (cap b) fun i =>
    ⟨r,_,(Complex.norm_of_nonneg p.le).le,cap d i,?_⟩
  have y : (r:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr p.ne'
  change B i = A i + ((r:ℂ) • ((r:ℂ)⁻¹ • (B-A))) i
  rw [smul_inv_smul₀ y]
  change B i = A i + (B i - A i)
  abel

theorem det_change (q : 1 ≤ u) (a : ‖A‖ ≤ u) (b : ‖B‖ ≤ u)
    (e : ‖B-A‖ ≤ r) (p : 0 < r) :
    ‖B.det - A.det‖ ≤ u^Fintype.card I * (Fintype.card I * r) := by
  have h := zero_lt_one.trans_le q
  have t {D : Matrix I I ℂ} (w : ‖D‖ ≤ u) : ‖(u:ℂ)⁻¹ • D‖ ≤ 1 := by
    rw [norm_smul,norm_inv,Complex.norm_of_nonneg h.le,inv_mul_le_iff₀ h,mul_one]
    exact w
  have v : ‖(u:ℂ)⁻¹ • B - (u:ℂ)⁻¹ • A‖ ≤ r := by
    rw [←smul_sub,norm_smul,norm_inv,Complex.norm_of_nonneg h.le]
    exact (mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ q)).trans e
  have z := unit_change (t a) (t b) v p
  rwa [Matrix.det_smul,Matrix.det_smul,←mul_sub,norm_mul,norm_pow,norm_inv,
    Complex.norm_of_nonneg h.le,inv_pow,inv_mul_le_iff₀ (by positivity)] at z

end ExactContacts.Sampling
