import XuGap.WardGramPressure

/-!
# Effective number of small modes

Each term is between zero and one. The trace formula will make
the sum jointly continuous without ordering any eigenvectors.
-/

noncomputable section
open scoped Matrix BigOperators
namespace XuGap.WardGram

variable {I : Type*} [Fintype I] [DecidableEq I] (A : Matrix I I ℂ)
    (p : ℕ) (t : ℝ)

def fraction (i : I) := t^(2*p) / band A p t i

def count := ∑ i, fraction A p t i

theorem band_pos (ht : 0 < t) (i : I) : 0 < band A p t i :=
  add_pos_of_nonneg_of_pos (pow_nonneg (levels_nonneg A i) _) (pow_pos ht _)

theorem fraction_range (ht : 0 < t) (i : I) :
    0 ≤ fraction A p t i ∧ fraction A p t i ≤ 1 := by
  constructor
  · exact div_nonneg (pow_nonneg ht.le _) (band_nonneg _ _ _ _)
  rw [fraction,div_le_iff₀ (band_pos A p t ht i),one_mul]
  exact le_add_of_nonneg_left (pow_nonneg (levels_nonneg A i) _)

theorem count_range (ht : 0 < t) :
    0 ≤ count A p t ∧ count A p t ≤ Fintype.card I := by
  refine ⟨Finset.sum_nonneg fun i _ => (fraction_range A p t ht i).1,?_⟩
  calc
    count A p t ≤ ∑ _ : I, (1:ℝ) :=
      Finset.sum_le_sum fun i _ => (fraction_range A p t ht i).2
    _ = _ := by simp

theorem smooth_det (ht : 0 < t) : (smooth A p t).det ≠ 0 := by
  rw [← norm_pos_iff,smooth_volume]
  exact Finset.prod_pos fun i _ => band_pos _ _ _ ht i

theorem count_trace (ht : 0 < t) :
    count A p t = t^(2*p) * ((smooth A p t)⁻¹).trace.re := by
  let M := smooth A p t
  let B := Matrix.diagonal fun i => ((band A p t i : ℂ))⁻¹
  have h : M * (frame A * B) = frame A := by
    rw [← Matrix.mul_assoc]
    unfold M B
    rw [smooth_frame, Matrix.mul_assoc, Matrix.diagonal_mul_diagonal]
    have he : (fun i => (band A p t i : ℂ) * (band A p t i : ℂ)⁻¹) =
        (fun _ : I => (1:ℂ)) := by
      funext i
      exact mul_inv_cancel₀ (by exact_mod_cast (band_pos A p t ht i).ne')
    rw [he,Matrix.diagonal_one,Matrix.mul_one]
  have hi : M⁻¹ * frame A = frame A * B := by
    have r := congrArg (M⁻¹ * ·) h
    change M⁻¹ * (M * (frame A * B)) = M⁻¹ * frame A at r
    rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul M (isUnit_iff_ne_zero.mpr
      (smooth_det A p t ht)), Matrix.one_mul] at r
    exact r.symm
  have he : (M⁻¹).trace = B.trace := by
    calc
      (M⁻¹).trace = (M⁻¹ * frame A * (frame A)ᴴ).trace := by
        rw [Matrix.mul_assoc, frame_onto, Matrix.mul_one]
      _ = _ := by rw [hi, Matrix.trace_mul_comm, ← Matrix.mul_assoc, frame_unit, Matrix.one_mul]
  change _ = _ * (M⁻¹).trace.re
  rw [he]
  unfold count fraction B
  simp only [Matrix.trace_diagonal,Complex.re_sum,Finset.mul_sum,← Complex.ofReal_inv,
    Complex.ofReal_re,div_eq_mul_inv]

#print axioms XuGap.WardGram.fraction
#print axioms XuGap.WardGram.count
#print axioms XuGap.WardGram.band_pos
#print axioms XuGap.WardGram.fraction_range
#print axioms XuGap.WardGram.count_range
#print axioms XuGap.WardGram.smooth_det
#print axioms XuGap.WardGram.count_trace

end XuGap.WardGram
