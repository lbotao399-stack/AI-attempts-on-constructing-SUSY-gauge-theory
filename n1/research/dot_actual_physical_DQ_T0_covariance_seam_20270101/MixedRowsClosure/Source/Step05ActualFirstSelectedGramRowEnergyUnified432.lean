import ActualOldNativeSelectedGramBindingUnified432

/-! Exact actual selected Gram energy decomposition and inactive
identity completion, before adding true first physical tree gap.
No arbitrary numerical window. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open XuGap.Sprint19 XuGap.ActualSelectedGramWindowBinding851 Matrix
open scoped BigOperators Matrix
variable {I G R:Type}[Fintype G][DecidableEq G][Fintype R]

def actualFirstSelectedRowMatrix432 (w:Windows I G)(A:Rows G R):Matrix R G ℝ:=
  fun r q=>w.coeff A r q

def actualFirstInactiveDiagonal432 (w:Windows I G):Matrix G G ℝ:=
  Matrix.diagonal (fun q=>if q∈w.active then 0 else 1)

theorem actualFirstSelectedGram_decompose432 (w:Windows I G)(A:Rows G R):
    fullSelectedGram w A=
      (actualFirstSelectedRowMatrix432 w A)ᵀ*actualFirstSelectedRowMatrix432 w A+
      actualFirstInactiveDiagonal432 w:=by
  classical
  ext q q'
  simp only [fullSelectedGram,Matrix.add_apply,Matrix.mul_apply,Matrix.transpose_apply,
    actualFirstSelectedRowMatrix432,actualFirstInactiveDiagonal432,Matrix.diagonal_apply]
  by_cases hq:q∈w.active <;> by_cases h:q=q' <;> simp_all

/-- Literal all-row energy before choosing positive reference
direct/noise subset. Inactive completed columns carry square once. -/
theorem actualFirstSelectedGram_energy432 (w:Windows I G)(A:Rows G R)(v:G→ℝ):
    v ⬝ᵥ (fullSelectedGram w A *ᵥ v)=
      ∑r:R,((actualFirstSelectedRowMatrix432 w A *ᵥ v) r)^2+
      ∑q:G,if q∈w.active then 0 else (v q)^2:=by
  classical
  rw [actualFirstSelectedGram_decompose432,Matrix.add_mulVec,dotProduct_add,
    ←Matrix.mulVec_mulVec,Matrix.dotProduct_mulVec,Matrix.vecMul_transpose]
  simp [dotProduct,actualFirstInactiveDiagonal432,Matrix.mulVec_diagonal,←pow_two,mul_ite]

/-- Exact structural row deletion: extending active v by zero
makes every unselected parent row with genuine structural hzero
identically zero; retaining all candidate rows therefore costs
no additional energy. -/
theorem actualFirstUnselectedRow_zero432
    (w:Windows I G)(A:Rows G R)(r:R)(v:G→ℝ)
    (hzero:∀q∈w.active,A.L r q=0):
    (actualFirstSelectedRowMatrix432 w A *ᵥ v) r=0:=by
  unfold Matrix.mulVec dotProduct
  apply Finset.sum_eq_zero
  intro q _
  by_cases h:q∈w.active
  · simp [actualFirstSelectedRowMatrix432,Windows.coeff,h,hzero q h]
  · simp [actualFirstSelectedRowMatrix432,Windows.coeff,h]

/-- Once the actual active direct/noise physical tree lower has
been proved, return exact completed Gram energy bound. The same
masked v enters row energy; inactive coordinates separately identity. -/
theorem actualFirstSelectedGram_lower432
    (w:Windows I G)(A:Rows G R)(lam:ℝ)(hlam:lam≤1)
    (hactive:∀v:G→ℝ,
      lam*(∑q:G,if q∈w.active then (v q)^2 else 0)≤
        ∑r:R,((actualFirstSelectedRowMatrix432 w A *ᵥ v) r)^2)
    (v:G→ℝ):
    lam*(∑q:G,(v q)^2)≤v ⬝ᵥ (fullSelectedGram w A *ᵥ v):=by
  classical
  rw [actualFirstSelectedGram_energy432]
  have hsplit:(∑q:G,(v q)^2)=
      (∑q:G,if q∈w.active then (v q)^2 else 0)+
      (∑q:G,if q∈w.active then 0 else (v q)^2):=by
    rw [←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro q _
    split_ifs <;> ring
  have hnon:0≤∑q:G,if q∈w.active then 0 else (v q)^2:=by
    apply Finset.sum_nonneg
    intro q _
    split_ifs <;> positivity
  rw [hsplit,mul_add]
  exact add_le_add (hactive v) (by nlinarith [mul_nonneg (sub_nonneg.mpr hlam) hnon])

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualFirstSelectedGram_energy432
