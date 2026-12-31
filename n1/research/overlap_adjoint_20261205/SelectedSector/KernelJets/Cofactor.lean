import KernelJets.Relative

/-! Every entry of the inverse relative matrix is the ratio of two determinants whose central rows have sum norm one. -/
namespace XuGap.KernelJets
noncomputable section
open scoped BigOperators

open WickJets Matrix
open scoped ContDiff
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : ℕ} {u : E} {D B : ℝ}
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable (A : E → Matrix ι ι ℝ) (u : E)
    (pos : ∀ w, (A w).PosDef)
    (hd : 0 ≤ D) (hb : 0 ≤ B)
    (data : ∀ i j, priced K u D B (fun w => A w i j))
    (inv : ∀ i j, ‖(A u)⁻¹ i j‖ ≤ B)

def detRate (n : ℕ) (D B : ℝ) := n*rowRate n D B

def invRate (n K : ℕ) (D B : ℝ) :=
  detRate n D B + expense K (fun y : ℝ => y⁻¹) 1 * detRate n D B

theorem invRate_nn {n K : ℕ} (hd : 0 ≤ D) (hb : 0 ≤ B) : 0 ≤ invRate n K D B := by
  unfold invRate detRate rowRate expense
  positivity

include pos hd hb data inv in
theorem relative_inverse (i j : ι) :
    priced K u (invRate (Fintype.card ι) K D B) 1
      (fun w => (relative A u w)⁻¹ i j) := by
  have small := relative_price A u pos hd hb data inv
  have pos' := relative_det A u pos
  have rhs := reciprocal (by unfold rowRate; positivity) small
    (by rw [relative_center A u pos,Matrix.det_one]) pos'
  have top := replaced (relative A u) (by unfold rowRate; positivity)
    (relative_row A u pos hd hb data inv) i j
  have h := multiply top rhs
  have eq (w : E) :
      ((relative A u w).updateRow j ((1 : Matrix ι ι ℝ) i)).det * (relative A u w).det⁻¹ =
      (relative A u w)⁻¹ i j := by
    rw [cramer _ (isUnit_iff_ne_zero.mpr (pos' w).ne'),mul_inv_cancel_right₀ (pos' w).ne']
  simp only [eq,one_mul] at h
  exact h

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
include pos in
theorem undo (w : E) : (A u)⁻¹ * (relative A u w)⁻¹ = (A w)⁻¹ := by
  rw [relative,Matrix.mul_inv_rev,Matrix.nonsing_inv_nonsing_inv _ (isUnit_iff_ne_zero.mpr (pos u).det_pos.ne'),← Matrix.mul_assoc,
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (pos u).det_pos.ne'),Matrix.one_mul]

include pos hd hb data inv in
theorem inverse (i j : ι) :
    priced K u (invRate (Fintype.card ι) K D B) (Fintype.card ι*B)
      (fun w => (A w)⁻¹ i j) := by
  rw [show (fun w => (A w)⁻¹ i j) = (fun w => ((A u)⁻¹ * (relative A u w)⁻¹) i j) from
    funext fun w => by rw [undo A u pos]]
  refine uniform_sum (fun l w => (A u)⁻¹ i l * (relative A u w)⁻¹ l j) ?_
  intro l
  have h := multiply (relax (constant K u ((A u)⁻¹ i l)) le_rfl le_rfl
    (norm_nonneg _) (inv i l)) (relative_inverse A u pos hd hb data inv l j)
  rwa [zero_add,mul_one] at h

end
end XuGap.KernelJets
#print axioms XuGap.KernelJets.detRate
#print axioms XuGap.KernelJets.invRate
#print axioms XuGap.KernelJets.invRate_nn
#print axioms XuGap.KernelJets.relative_inverse
#print axioms XuGap.KernelJets.undo
#print axioms XuGap.KernelJets.inverse
