import XuGap.WardGramClip

/-!
# Cost and volume of the clipped comparison
-/

noncomputable section
open scoped Matrix Matrix.L2OpNorm BigOperators
namespace XuGap.WardGram

variable {I : Type*} [Fintype I] [DecidableEq I] (A : Matrix I I ℂ) {t : ℝ}

def clipInverse (t : ℝ) :=
  frame A * Matrix.diagonal (fun i => ((clipped A t i)⁻¹ : ℝ) : I → ℂ)

theorem clip_right (ht : 0 < t) : clip A t * clipInverse A t = 1 := by
  have e : (fun i => (clipped A t i:ℂ) * (((clipped A t i)⁻¹:ℝ):ℂ)) =
      (fun _ : I => (1:ℂ)) := by
    funext i
    rw [← Complex.ofReal_mul, mul_inv_cancel₀ (clip_pos A ht i).ne',Complex.ofReal_one]
  unfold clip liftDiag clipInverse
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc (frame A)ᴴ,frame_unit,Matrix.one_mul,
    Matrix.diagonal_mul_diagonal]
  change Matrix.diagonal
    (fun i => (clipped A t i:ℂ) * (((clipped A t i)⁻¹:ℝ):ℂ)) = 1
  rw [e,Matrix.diagonal_one]

theorem clip_unit (ht : 0 < t) : IsUnit (clip A t) :=
  Matrix.exists_right_inverse_iff_isUnit.mp ⟨_,clip_right A ht⟩

theorem clip_cost [Nonempty I] (ht : 0 < t) : ‖(clip A t)⁻¹‖ ≤ t⁻¹ := by
  rw [Matrix.inv_eq_right_inv (clip_right A ht),clipInverse]
  apply (norm_mul_le _ _).trans
  rw [XuGap.ActualU1MatrixSpectralU01.unitary_norm _ (frame_unit A),one_mul]
  apply XuGap.ActualU1MatrixSpectralU01.diagonal_norm_le _ _ (by positivity)
  intro i
  change ‖(((clipped A t i)⁻¹:ℝ):ℂ)‖ ≤ t⁻¹
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (clip_pos A ht i))]
  exact inv_anti₀ ht (le_max_left _ _)

theorem clip_volume (ht : 0 < t) : ‖(clip A t).det‖ = ∏ i, clipped A t i := by
  rw [clip,liftDiag,Matrix.det_mul,Matrix.det_conjTranspose,
    norm_mul,norm_star,frame_volume,mul_one,Matrix.det_diagonal,norm_prod]
  exact Finset.prod_congr rfl fun i _ => by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (clip_pos A ht i)]

#print axioms XuGap.WardGram.clipInverse
#print axioms XuGap.WardGram.clip_right
#print axioms XuGap.WardGram.clip_unit
#print axioms XuGap.WardGram.clip_cost
#print axioms XuGap.WardGram.clip_volume

end XuGap.WardGram
