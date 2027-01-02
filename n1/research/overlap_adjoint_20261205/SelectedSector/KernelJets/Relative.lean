import KernelJets.RowChange
import KernelJets.Centered
import Mathlib.Analysis.Matrix.PosDef

/-! Only one inverse at the fixed point enters the relative covariance. The row bound is applied before computing any varying inverse. -/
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
open scoped Matrix

def relative (w : E) := A w * (A u)⁻¹

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
include pos in
theorem relative_center : relative A u u = 1 :=
  Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (pos u).det_pos.ne')

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
include pos in
theorem relative_det (w : E) : 0 < (relative A u w).det := by
  rw [relative,det_mul,det_nonsing_inv,Ring.inverse_eq_inv']
  exact mul_pos (pos w).det_pos (inv_pos.mpr (pos u).det_pos)

include data inv in
theorem relative_entry (i j : ι) :
    priced K u D (Fintype.card ι*(B*B)) (fun w => relative A u w i j) := by
  refine uniform_sum (fun k w => A w i k * (A u)⁻¹ k j) ?_
  intro k
  have c := multiply (data i k) (relax (constant K u ((A u)⁻¹ k j))
    le_rfl le_rfl (norm_nonneg _) (inv k j))
  rwa [add_zero] at c

def rowRate (n : ℕ) (D B : ℝ) := D*(1+n*(n*(B*B)))

include pos hd hb data inv in
theorem relative_row (i : ι) :
    priced K u (rowRate (Fintype.card ι) D B) 1
      (fun w => WithLp.toLp 1 (relative A u w i)) := by
  refine row (fun w => relative A u w i) hd (by positivity : 0 ≤ (Fintype.card ι:ℝ)*(B*B))
    (relative_entry A u data inv i) ?_
  rw [relative_center A u pos]
  exact (identity_row i).le

include pos hd hb data inv in
theorem relative_price :
    priced K u (Fintype.card ι*rowRate (Fintype.card ι) D B) 1
      (fun w => (relative A u w).det) :=
  at_identity (by unfold rowRate; positivity) _ (relative_row A u pos hd hb data inv)

end
end XuGap.KernelJets
#print axioms XuGap.KernelJets.relative
#print axioms XuGap.KernelJets.relative_center
#print axioms XuGap.KernelJets.relative_det
#print axioms XuGap.KernelJets.relative_entry
#print axioms XuGap.KernelJets.rowRate
#print axioms XuGap.KernelJets.relative_row
#print axioms XuGap.KernelJets.relative_price
