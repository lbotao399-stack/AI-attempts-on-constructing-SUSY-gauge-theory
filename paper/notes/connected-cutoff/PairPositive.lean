import PairGenerating
import SourceAffine
import SourceConjugate
import SourceKernel

/-! # Positivity on the full orthant of chiral colour sources -/
set_option maxHeartbeats 750000
namespace Paper.Occupied
open Matrix
open scoped ComplexOrder
noncomputable section
variable {N : ℕ+}

private theorem realForm_commutes (s : Lattice N × Fin 3 × Bool → ℂ) :
    onSpin realForm * diagonal (fun i => star (s ((pairs N).symm i).1)) =
      diagonal (fun i => star (s ((pairs N).symm i).1)) * onSpin realForm := by
  ext ⟨x,i,a⟩ ⟨y,j,b⟩
  rw [Matrix.mul_diagonal,Matrix.diagonal_mul]
  by_cases h : x = y
  · subst y
    by_cases he : a = b
    · subst b
      fin_cases i <;> fin_cases j <;>
        simp [onSpin,realForm,pairs]
    · simp [onSpin,Matrix.one_apply,he]
  · simp [onSpin,h]

variable (cut : Lattice N) (U : GaugeField N) (h : Regular U)
include h

theorem pairGenerating_ne (s : Lattice N × Fin 3 × Bool → ℂ)
    (hs : ∀ i, 0 < (s i).re) : pairGenerating cut U s ≠ 0 :=
  mt (pairGenerating_zero_iff cut U h s).mp
    (source_overlap_det_ne cut U h _ (fun i => hs ((pairs N).symm i).1))

theorem pairGenerating_conj (s : Lattice N × Fin 3 × Bool → ℂ)
    (hs : pairGenerating cut U s = 0) : pairGenerating cut U (fun i => star (s i)) = 0 := by
  have hJ : (onSpin (N:=N) realForm).det ≠ 0 := by
    have hu : (onSpin (N:=N) realForm)ᵀ * onSpin realForm = 1 := by
      rw [spin_transpose,spin_mul,real_unit,spin_one]
    have he := congrArg Matrix.det hu
    rw [det_mul,det_one] at he
    exact right_ne_zero_of_mul (ne_zero_of_eq_one he)
  rw [pairGenerating_zero_iff cut U h] at hs ⊢
  exact source_conjugate _ _ _ field_unit.ne_zero hJ (overlap_conj cut U h)
    (fun i => s ((pairs N).symm i).1) (realForm_commutes s) hs

theorem pairGenerating_half : 0 < pairGenerating cut U (fun _ => (1/2:ℂ)) := by
  have he : pairedSource (pairs N) (fun _ => (1/2:ℂ)) =
      ((1/2:ℝ):ℂ) • onSpin (N:=N) chargeConj := by
    ext i j
    rw [pairedSource,Matrix.mul_diagonal,Matrix.smul_apply,smul_eq_mul,charge_pairing]
    push_cast
    exact mul_comm _ _
  rw [pairGenerating,he,sigma_mass cut U h _ (by norm_num),
    mul_div_cancel_left₀ _ sigmaConstant_ne,massPoly_eval,
    Complex.conj_eq_iff_re.mp (gluino_real cut U h _)]
  exact gluino_pos cut U h (by norm_num) (by norm_num)

theorem pairGenerating_pos (s : Lattice N × Fin 3 × Bool → ℝ)
    (hs : ∀ i, 0 < s i) : 0 < pairGenerating cut U (fun i => (s i : ℂ)) :=
  source_affine_pos _ (pairGenerating_update cut U) (pairGenerating_ne cut U h)
    (pairGenerating_conj cut U h) (pairGenerating_half cut U h) s hs

theorem pairGenerating_difference (v : List (Lattice N × Fin 3 × Bool)) :
    0 ≤ sourceDifference (pairGenerating cut U) v (fun _ => 0) :=
  source_affine_difference _ (pairGenerating_update cut U) (pairGenerating_ne cut U h)
    (pairGenerating_conj cut U h) (pairGenerating_half cut U h) v

end
end Paper.Occupied
