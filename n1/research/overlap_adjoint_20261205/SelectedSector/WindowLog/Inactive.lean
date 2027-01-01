import WindowLog.Local

/-! Identity completion on inactive inputs is preserved by every shifted compression. An inactive row and column are canonical coordinate vectors times the scalar resolvent. -/
namespace XuGap.WindowLog
noncomputable section
open scoped BigOperators

open ActualPrincipalGramSpectral851 ActualPhysicalWindowResidual851
open Matrix Filter Topology MeasureTheory
open scoped Matrix.Norms.Operator

variable {G : Type} [Fintype G] [DecidableEq G]
    {A C H U V : Matrix G G ℝ} {O : NativeWindowRoster G}
    {M b q u : ℝ}
open Set
variable {i : G} (p : A.PosDef) (a : ∀ j, A i j = (1 : Matrix G G ℝ) i j)

omit [Fintype G] [DecidableEq G] in
theorem reflect (p : A.IsHermitian) (i j : G) : A j i = A i j := by
  simpa only [Matrix.conjTranspose_apply,star_trivial] using congrArg (fun X => X i j) p.eq

include a in
theorem mul_row (C : Matrix G G ℝ) (u : ℝ) (j : G) :
    ((A + u • (1 : Matrix G G ℝ))*C) i j = (1+u)*C i j := by
  simp only [Matrix.mul_apply,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,a,Matrix.one_apply]
  simp [add_mul,Finset.sum_add_distrib]

include p a in
theorem inverse_row (hu : 0 ≤ u) (j : G) :
    (A+u • (1 : Matrix G G ℝ))⁻¹ i j = (1+u)⁻¹ * (1 : Matrix G G ℝ) i j := by
  have s := p.add_posSemidef (Matrix.PosSemidef.one.smul hu)
  have e := mul_row a (A+u • (1 : Matrix G G ℝ))⁻¹ u j
  rw [WindowJets.inverse_right s] at e
  rw [e,inv_mul_cancel_left₀ (by positivity)]

include p a in
theorem inactive_log :
    reading p.1 Real.log i i = 0 := by
  rw [← (integral p i i).2]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
  rw [integrand,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,inverse_row p a (le_of_lt hv),sub_self]
  rfl

omit [Fintype G] in
include a in
theorem patch_row (O : NativeWindowRoster G) (k : G) (h : i ∈ O.patch k) (j : O.patch k) :
    patch A O k ⟨i,h⟩ j = (1 : Matrix (O.patch k) (O.patch k) ℝ) ⟨i,h⟩ j := by
  change A i j.val = _
  rw [a,← Matrix.submatrix_one _ (O.embed k).injective]
  rfl

omit [Fintype G] in
include p a in
theorem assembled_row (O : NativeWindowRoster G) (hu : 0 ≤ u) (j : G) :
    actualRtilde A O u i j = (1+u)⁻¹ * (1 : Matrix G G ℝ) i j := by
  by_cases hj : i ∈ O.patch j
  · rw [actualRtilde,dif_pos hj,patch_shift,inverse_row (patch_pos p O j) (patch_row a O j hj) hu]
    rw [Matrix.one_apply,Matrix.one_apply]
    simp only [NativeWindowRoster.index,Subtype.mk.injEq]
  have ne : i ≠ j := by rintro rfl; exact hj (O.center _)
  simp only [actualRtilde,dif_neg hj,Matrix.one_apply,if_neg ne,mul_zero]

omit [Fintype G] in
include p a in
theorem assembled_col (O : NativeWindowRoster G) (hu : 0 ≤ u) (j : G) :
    actualRtilde A O u j i = (1+u)⁻¹ * (1 : Matrix G G ℝ) i j := by
  by_cases hj : j ∈ O.patch i
  · have s := (patch_pos p O i).add_posSemidef (Matrix.PosSemidef.one.smul hu)
    rw [actualRtilde,dif_pos hj,patch_shift,reflect s.inv.1 (O.index i),NativeWindowRoster.index,
      inverse_row (patch_pos p O i) (patch_row a O i (O.center i)) hu]
    rw [Matrix.one_apply,Matrix.one_apply]
    simp only [Subtype.mk.injEq]
  have ne : i ≠ j := by rintro rfl; exact hj (O.center _)
  simp only [actualRtilde,dif_neg hj,Matrix.one_apply,if_neg ne,mul_zero]

end
end XuGap.WindowLog
#print axioms XuGap.WindowLog.reflect
#print axioms XuGap.WindowLog.mul_row
#print axioms XuGap.WindowLog.inverse_row
#print axioms XuGap.WindowLog.inactive_log
#print axioms XuGap.WindowLog.patch_row
#print axioms XuGap.WindowLog.assembled_row
#print axioms XuGap.WindowLog.assembled_col
