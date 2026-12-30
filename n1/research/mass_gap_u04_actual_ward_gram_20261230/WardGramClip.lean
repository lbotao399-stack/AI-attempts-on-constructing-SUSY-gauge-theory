import XuGap.WardGramSpectrum

/-!
# Clipping only the low singular values

No blow-up from a zero singular value. The comparison does not
change the volume factor from any mode above the threshold.
-/

noncomputable section
open scoped Matrix BigOperators
namespace XuGap.WardGram

variable {I : Type*} [Fintype I] [DecidableEq I] (A : Matrix I I ℂ)

def singular (i : I) := Real.sqrt (levels A i)

def clipped (t : ℝ) (i : I) := max t (singular A i)

def liftDiag (v : I → ℝ) := Matrix.diagonal (fun i => (v i:ℂ)) * (frame A)ᴴ

def clip (t : ℝ) := liftDiag A (clipped A t)

theorem singular_sq (i : I) : singular A i ^ 2 = levels A i :=
  Real.sq_sqrt (levels_nonneg A i)

theorem clip_pos {t : ℝ} (ht : 0 < t) (i : I) : 0 < clipped A t i :=
  lt_of_lt_of_le ht (le_max_left _ _)

theorem lift_energy (v : I → ℝ) (T : Matrix I I ℂ) :
    energy (liftDiag A v * T) =
      ∑ i, v i ^ 2 * ∑ j, ‖((frame A)ᴴ * T) i j‖ ^ 2 := by
  rw [liftDiag, Matrix.mul_assoc, energy_eq]
  simp only [Matrix.diagonal_mul,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,
    sq_abs,Finset.mul_sum]

theorem spectral_energy (T : Matrix I I ℂ) :
    energy (A * T) =
      ∑ i, levels A i * ∑ j, ‖((frame A)ᴴ * T) i j‖ ^ 2 := by
  rw [energy_gram,spectral,← diagonal_energy,
    Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose]
  simp only [Matrix.mul_assoc]

theorem clip_dominates (t : ℝ) : Dominated A (clip A t) := by
  intro T
  rw [spectral_energy,clip,lift_energy]
  refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_ (by positivity)
  rw [← singular_sq]
  exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_max_right _ _) _

#print axioms XuGap.WardGram.singular
#print axioms XuGap.WardGram.clipped
#print axioms XuGap.WardGram.liftDiag
#print axioms XuGap.WardGram.clip
#print axioms XuGap.WardGram.singular_sq
#print axioms XuGap.WardGram.clip_pos
#print axioms XuGap.WardGram.lift_energy
#print axioms XuGap.WardGram.spectral_energy
#print axioms XuGap.WardGram.clip_dominates

end XuGap.WardGram
