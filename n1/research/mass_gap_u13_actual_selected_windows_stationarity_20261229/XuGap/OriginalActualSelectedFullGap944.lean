import XuGap.OriginalActualSelectedLocalGap944

/-! Original selected precision quadratic form including identity on
inactive coordinates, same actual affine row matrix and actual local
active gap. No omitted-row or independent reference covariance. -/
noncomputable section
namespace XuGap.MagneticGrid
open Matrix Finset
open scoped BigOperators Matrix
open XuGap.Sprint19
variable {I G R:Type*} [Fintype G] [DecidableEq G] [Fintype R] [DecidableEq R]

def actualSelectedInactiveMass944 (w:Windows I G) (v:G→ℝ):ℝ:=
  ∑ x:G,if x∉w.active then (v x)^2 else 0

omit [DecidableEq R] in
theorem originalActualFullPrecisionForm944 (w:Windows I G) (A:Rows G R) (v:G→ℝ):
    v ⬝ᵥ ((originalActualFullPrecision944 w A)*ᵥv)=
      actualSelectedRowsEnergy944 w A v+actualSelectedInactiveMass944 w v:=by
  let L:Matrix R G ℝ:=Matrix.of (w.coeff A)
  let d:G→ℝ:=fun x=>if x∉w.active then 1 else 0
  have hD:originalActualFullPrecision944 w A=L.transpose*L+Matrix.diagonal d:=by
    ext x y
    simp only [originalActualFullPrecision944,Matrix.of_apply,Matrix.add_apply,Matrix.mul_apply,
      Matrix.transpose_apply,L,Matrix.diagonal_apply,d]
    split_ifs <;> simp_all
  rw [hD,Matrix.add_mulVec,dotProduct_add]
  have hGram:v ⬝ᵥ (L.transpose*L)*ᵥv=(L*ᵥv) ⬝ᵥ (L*ᵥv):=by
    rw [←Matrix.mulVec_mulVec,Matrix.dotProduct_mulVec,Matrix.vecMul_transpose]
  rw [hGram]
  congr 1
  · simp [actualSelectedRowsEnergy944,actualSelectedRowRead944,dotProduct,Matrix.mulVec,L,pow_two]
  · unfold actualSelectedInactiveMass944
    simp only [Matrix.mulVec_diagonal,dotProduct,d]
    apply Finset.sum_congr rfl
    intro x _
    split_ifs <;> simp [pow_two]

omit [Fintype R] [DecidableEq R] in
theorem originalActualSelectedMassSplit944 (w:Windows I G) (v:G→ℝ):
    (∑ x:G,(v x)^2)=actualSelectedActiveMass944 w v+actualSelectedInactiveMass944 w v:=by
  unfold actualSelectedActiveMass944 actualSelectedInactiveMass944
  have h:(∑ x∈w.active,(v x)^2)=∑ x:G,if x∈w.active then (v x)^2 else 0:=by
    rw [←Finset.sum_filter]
    simp
  rw [h,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  by_cases hx:x∈w.active <;> simp [hx]

omit [DecidableEq R] in
theorem originalActualSelectedFullGap944 (w:Windows I G) (A:Rows G R)
    (v:G→ℝ) (B:ℝ) (J:ℕ) (hB:0≤B)
    (hactive:actualSelectedActiveMass944 w v≤2*B*(J:ℝ)*actualSelectedRowsEnergy944 w A v):
    (∑ x:G,(v x)^2)≤(1+2*B*(J:ℝ))*(v ⬝ᵥ ((originalActualFullPrecision944 w A)*ᵥv)):=by
  rw [originalActualSelectedMassSplit944 w v,originalActualFullPrecisionForm944 w A v]
  have hE:0≤actualSelectedRowsEnergy944 w A v:=Finset.sum_nonneg fun _ _=>sq_nonneg _
  have hI:0≤actualSelectedInactiveMass944 w v:=by
    unfold actualSelectedInactiveMass944
    apply Finset.sum_nonneg
    intro x _
    split_ifs <;> positivity
  have hEI:0≤2*B*(J:ℝ)*actualSelectedInactiveMass944 w v:=by positivity
  nlinarith only [hactive,hE,hEI]

#print axioms originalActualFullPrecisionForm944
#print axioms originalActualSelectedMassSplit944
#print axioms originalActualSelectedFullGap944
end XuGap.MagneticGrid
