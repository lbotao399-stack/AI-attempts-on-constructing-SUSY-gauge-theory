import MatrixBand

/-!
# Comparing the two actual matrix projections by weighted rows

The adjoint supplies the column bound. An absolute row difference
strictly less than one transfers the rank, without any gap along
an interpolating path.
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1350000
set_option maxRecDepth 4000

open Finset Matrix Module
open XuGap.ActualFiniteSU2OverlapU01 (Slot Op)
open XuGap.ActualMagneticGraphBound
variable {n : ℕ}

theorem flatten_norm_sq (v : Fields n) :
    ‖v‖^2 = ∑ i, ‖flatten n v i‖^2 := by
  apply Complex.ofReal_injective
  have h : ⟪v,v⟫_ℂ = (‖v‖:ℂ)^2 := inner_self_eq_norm_sq_to_K v
  rw [Complex.ofReal_pow,←h,flatten_inner,Complex.ofReal_sum]
  apply sum_congr rfl
  intro i _
  rw [Pi.star_apply,Complex.star_def,←Complex.normSq_eq_conj_mul_self,Complex.sq_norm]

theorem scalar_row (A : Op n) (v : Slot n → ℂ) (i : Slot n)
    {a : ℝ} (bound : (∑ j, ‖A i j‖) ≤ a) :
    ‖(A *ᵥ v) i‖^2 ≤ a * (∑ j, ‖A i j‖ * ‖v j‖^2) := by
  have h := sum_mul_sq_le_sq_mul_sq univ
    (fun j => Real.sqrt ‖A i j‖) (fun j => Real.sqrt ‖A i j‖ * ‖v j‖)
  simp only [← mul_assoc,mul_pow,←sq,Real.sq_sqrt (norm_nonneg _)] at h
  have l : ‖(A *ᵥ v) i‖ ≤ ∑ j, ‖A i j‖ * ‖v j‖ :=
    (norm_sum_le _ _).trans (sum_le_sum fun j _ => norm_mul_le _ _)
  exact (pow_le_pow_left₀ (norm_nonneg _) l 2).trans (h.trans
    (mul_le_mul_of_nonneg_right bound (sum_nonneg (fun _ _ => by positivity))))

theorem matrix_row_bound (w : Slot n → Slot n → ℝ) (hw : ∀ i j, 1 ≤ w i j)
    (hs : ∀ i j, w i j = w j i) (A : Op n) (self : Aᴴ = A)
    {a : ℝ} (ha : 0 ≤ a) (r : rowBound w A a) (v : Fields n) :
    ‖onFields A v‖ ≤ a * ‖v‖ := by
  have c := hermitian_col w hs A self a r
  have row (i) : (∑ j, ‖A i j‖) ≤ a := by
    refine le_trans (sum_le_sum (fun j _ => ?_)) (r i)
    exact le_mul_of_one_le_left (norm_nonneg _) (hw i j)
  have col (j) : (∑ i, ‖A i j‖) ≤ a := by
    refine le_trans (sum_le_sum (fun i _ => ?_)) (c j)
    exact le_mul_of_one_le_left (norm_nonneg _) (hw i j)
  apply le_of_sq_le_sq _ (by positivity)
  rw [flatten_norm_sq,flatten_onFields,mul_pow,flatten_norm_sq]
  refine (sum_le_sum (fun i _ => scalar_row A (flatten n v) i (row i))).trans ?_
  rw [←mul_sum,sum_comm,sq,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ ha
  rw [mul_sum]
  apply sum_le_sum
  intro j _
  rw [← sum_mul]
  exact mul_le_mul_of_nonneg_right (col j) (sq_nonneg _)

theorem matrix_near (w : Slot n → Slot n → ℝ) (hw : ∀ i j, 1 ≤ w i j)
    (hs : ∀ i j, w i j = w j i) (M H F : Op n) (mself : Mᴴ=M) (fself : Fᴴ=F)
    {a b : ℝ} (ha : 0≤a) (hb : 0≤b) (small : a+b < 1)
    (mh : rowBound w (M-H) a) (fh : rowBound w (F-H) b)
    (v : Fields n) (hv : v ≠ 0) :
    ‖onFields M v - onFields F v‖ < ‖v‖ := by
  have hf : rowBound w (H-F) b := by
    rw [← neg_sub F H]
    simpa only [rowBound,Matrix.neg_apply,norm_neg] using fh
  have e : M-F = (M-H)+(H-F) := by abel
  have hd : rowBound w (M-F) (a+b) := by
    rw [e]
    exact row_add w (fun i j => (zero_le_one.trans (hw i j))) _ _ _ _ mh hf
  have self : (M-F)ᴴ=M-F := by rw [conjTranspose_sub,mself,fself]
  have sub : onFields M v - onFields F v = onFields (M-F) v := by
    apply (flatten n).injective
    rw [map_sub,flatten_onFields,flatten_onFields,flatten_onFields,sub_mulVec]
  rw [sub]
  exact (matrix_row_bound w hw hs _ self (add_nonneg ha hb) hd v).trans_lt
    (mul_lt_of_lt_one_left (norm_pos_iff.mpr hv) small)

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.flatten_norm_sq
#print axioms XuGap.MagneticGrid.scalar_row
#print axioms XuGap.MagneticGrid.matrix_row_bound
#print axioms XuGap.MagneticGrid.matrix_near
