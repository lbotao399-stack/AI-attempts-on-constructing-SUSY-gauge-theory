import XuGap.WardGramClipInv

/-!
# An algebraic majorant for the small singular values

Use the determinant of a polynomial rather than any ordered spectrum
in the measurable envelope. Higher powers suppress the cost from
the ultraviolet modes.
-/

noncomputable section
open scoped Matrix BigOperators
namespace XuGap.WardGram

variable {I : Type*} [Fintype I] [DecidableEq I] (A : Matrix I I ℂ)

def peak (t : ℝ) := Real.sqrt (∏ i, clipped A t i)

def smooth (p : ℕ) (t : ℝ) :=
  (Aᴴ * A) ^ p + ((t^(2*p):ℝ):ℂ) • (1 : Matrix I I ℂ)

def band (p : ℕ) (t : ℝ) (i : I) := levels A i ^ p + t^(2*p)

theorem apply_frame : (Aᴴ*A) * frame A =
    frame A * Matrix.diagonal (fun i => (levels A i:ℂ)) := by
  rw [spectral,Matrix.mul_assoc (_ * Matrix.diagonal _),frame_unit,Matrix.mul_one]

theorem frame_power (p : ℕ) : (Aᴴ*A)^p * frame A =
    frame A * (Matrix.diagonal (fun i => (levels A i:ℂ)))^p := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [pow_succ,Matrix.mul_assoc,apply_frame,← Matrix.mul_assoc,ih,Matrix.mul_assoc,pow_succ]

theorem smooth_frame (p : ℕ) (t : ℝ) :
    smooth A p t * frame A =
      frame A * Matrix.diagonal (fun i => (band A p t i:ℂ)) := by
  unfold smooth
  rw [add_mul,frame_power,Matrix.diagonal_pow,smul_mul_assoc,one_mul]
  have he : Matrix.diagonal (fun i => (band A p t i:ℂ)) =
      Matrix.diagonal ((fun i => (levels A i:ℂ)) ^ p) +
      ((t^(2*p):ℝ):ℂ) • (1 : Matrix I I ℂ) := by
    ext i j
    by_cases h : i = j
    · subst j; simp [band]
    · simp [Matrix.diagonal_apply_ne _ h,Matrix.one_apply,h]
  rw [he,mul_add,mul_smul_comm,mul_one]

theorem band_nonneg (p : ℕ) (t : ℝ) (i : I) : 0 ≤ band A p t i := by
  rw [band,pow_mul]
  exact add_nonneg (pow_nonneg (levels_nonneg _ _) _) (pow_nonneg (sq_nonneg _) _)

theorem smooth_volume (p : ℕ) (t : ℝ) :
    ‖(smooth A p t).det‖ = ∏ i, band A p t i := by
  have h := congrArg (fun M : Matrix I I ℂ => ‖M.det‖) (smooth_frame A p t)
  simp only [Matrix.det_mul,norm_mul,frame_volume,one_mul,mul_one,Matrix.det_diagonal,
    norm_prod] at h
  rw [h]
  exact Finset.prod_congr rfl fun i _ => by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (band_nonneg A p t i)]

#print axioms XuGap.WardGram.peak
#print axioms XuGap.WardGram.smooth
#print axioms XuGap.WardGram.band
#print axioms XuGap.WardGram.apply_frame
#print axioms XuGap.WardGram.frame_power
#print axioms XuGap.WardGram.smooth_frame
#print axioms XuGap.WardGram.band_nonneg
#print axioms XuGap.WardGram.smooth_volume

end XuGap.WardGram
