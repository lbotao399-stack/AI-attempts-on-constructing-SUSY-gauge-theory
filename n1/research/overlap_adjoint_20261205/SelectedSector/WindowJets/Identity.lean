import WindowJets.Majorant
import KernelJets.Cofactor

/-! Use the cofactor calculation for smoothness only. The actual derivative bounds will come from the centered two-parameter resolvent equation. -/
namespace XuGap.WindowJets
noncomputable section
open scoped BigOperators

open WickJets Matrix
open scoped ContDiff
open Filter Topology
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : ℕ} {u : E} {t D B P Q : ℝ} {f g : E → ℝ}

variable {G I : Type} [Fintype G] [Fintype I] (e : I ↪ G)
    {A R S : Matrix G G ℝ}

variable [DecidableEq I] (M : E → Matrix I I ℝ)
  (pos : ∀ w, (M w).PosDef) (ht : 0 ≤ t) (lt : t ≤ 1) (hd : 0 ≤ D)
  (ha : ∀ i j, 0 ≤ A i j) (hr : ∀ i j, 0 ≤ R i j)
  (m : ∀ i j, marked K u t D (A (e i) (e j)) (fun w => M w i j))
  (r : ∀ i j, ‖(M u)⁻¹ i j‖ ≤ R (e i) (e j))

omit [Fintype G] in
include pos hd m r ha hr in
theorem smooth_inverse (i j : I) :
    ContDiff ℝ K (fun w => (M w)⁻¹ i j) := by
  let p := fun i j => A (e i) (e j) + R (e i) (e j)
  have nn (i j) : 0 ≤ p i j := add_nonneg (ha _ _) (hr _ _)
  have above (l k) : p l k ≤ ∑ i, ∑ j, p i j :=
    (Finset.single_le_sum (f := p l) (fun _ _ => nn l _) (Finset.mem_univ k)).trans
      (Finset.single_le_sum (f := fun i => ∑ j, p i j)
        (fun i _ => Finset.sum_nonneg fun j _ => nn i j) (Finset.mem_univ l))
  exact (KernelJets.inverse M u pos hd ((nn i j).trans (above i j))
    (fun l k => KernelJets.relax (m l k).plain hd le_rfl (ha _ _)
      ((le_add_of_nonneg_right (hr _ _)).trans (above l k)))
    (fun l k => (r l k).trans ((le_add_of_nonneg_left (ha _ _)).trans (above l k))) i j).1

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
include pos in
theorem resolvent (w : E) : (M w)⁻¹ =
    (M u)⁻¹ + (M u)⁻¹ * ((M u - M w) * (M w)⁻¹) := by
  rw [Matrix.sub_mul,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (pos w).det_pos.ne'),
    Matrix.mul_sub,← Matrix.mul_assoc,
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (pos u).det_pos.ne'),
    Matrix.one_mul,Matrix.mul_one,add_sub_cancel]

end
end XuGap.WindowJets
#print axioms XuGap.WindowJets.smooth_inverse
#print axioms XuGap.WindowJets.resolvent
