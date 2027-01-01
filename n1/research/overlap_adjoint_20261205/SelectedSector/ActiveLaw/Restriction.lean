import ActiveLaw.Completion

/-! Zero extension of active Gaussian arguments recovers the full ordered quadratic forms. Inversion commutes with restriction here because inactive columns split off. -/
namespace XuGap.ActiveLaw
noncomputable section
open scoped BigOperators

open Matrix MeasureTheory Filter Topology
open WindowLog (Split)
open scoped Matrix.Norms.Operator

variable {G : Type} [Fintype G] [DecidableEq G]
    {A C : Matrix G G ℝ} {s : Finset G} {g : ℝ} {z : G → ℝ}

omit [DecidableEq G] in
theorem support_sum (s : Finset G) (v : G → ℝ) (e : ∀ i, i ∉ s → v i = 0) :
    ∑ i, v i = ∑ i : s, v i := by
  rw [← Finset.sum_subset (Finset.subset_univ s) (fun i _ hi => e i hi)]
  exact Finset.sum_subtype _ (fun _ => Iff.rfl) _

omit [Fintype G] in
theorem fill_inside (v : s → ℝ) (i : s) : fill s v i = v i := by
  simp [fill,i.property]

omit [Fintype G] in
theorem restore (e : ∀ i, i ∉ s → z i = 0) :
    fill s (fun i => z i) = z := by
  funext i
  by_cases hi : i ∈ s <;> simp [fill,hi,e]

omit [Fintype G] in
theorem affine (s : Finset G) (x v : s → ℝ) (g : ℝ) :
    fill s (x + g • v) = fill s x + g • fill s v := by
  funext i
  by_cases hi : i ∈ s <;> simp [fill,hi]

theorem active_mul (h : ∀ i, i ∉ s → Split A i 1) (C : Matrix G G ℝ) :
    active s (A*C) = active s A * active s C := by
  ext i j
  simp only [active,Matrix.submatrix_apply,Matrix.mul_apply]
  apply support_sum
  intro k hk
  have ne : k ≠ i.val := fun e => hk (e.symm ▸ i.property)
  rw [(h k hk i).2,Matrix.one_apply,if_neg ne,mul_zero,zero_mul]

theorem active_inverse (p : A.PosDef) (h : ∀ i, i ∉ s → Split A i 1) :
    (active s A)⁻¹ = active s A⁻¹ := by
  apply Matrix.inv_eq_right_inv
  rw [← active_mul h,WindowJets.inverse_right p]
  exact Matrix.submatrix_one _ Subtype.val_injective

theorem fill_quadratic (s : Finset G) (A : Matrix G G ℝ) (v : s → ℝ) :
    fill s v ⬝ᵥ (A *ᵥ fill s v) = v ⬝ᵥ (active s A *ᵥ v) := by
  simp only [dotProduct,Matrix.mulVec,active,Matrix.submatrix_apply]
  rw [support_sum s _ (by intro i hi; simp [fill,hi])]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [fill_inside,support_sum s _ (by intro j hj; simp [fill,hj])]
  simp only [fill_inside]

end
end XuGap.ActiveLaw
#print axioms XuGap.ActiveLaw.support_sum
#print axioms XuGap.ActiveLaw.fill_inside
#print axioms XuGap.ActiveLaw.restore
#print axioms XuGap.ActiveLaw.affine
#print axioms XuGap.ActiveLaw.active_mul
#print axioms XuGap.ActiveLaw.active_inverse
#print axioms XuGap.ActiveLaw.fill_quadratic
