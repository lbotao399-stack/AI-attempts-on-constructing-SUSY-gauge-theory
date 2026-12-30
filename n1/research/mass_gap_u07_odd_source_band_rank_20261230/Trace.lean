import PairObserver.Volume
import VacuumRank.Diagonal

/-! Trace bounds for rectangular matrices and shifts of the two endpoints. -/
noncomputable section
namespace ParityRank
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Matrix Finset PairObserver
open scoped Matrix.L2OpNorm InnerProductSpace
variable {α ι : Type} [Fintype α] [Fintype ι]

theorem trace_hs (A B : Matrix α ι ℂ) :
    ‖trace (A * Bᴴ)‖^2 ≤ size A * size B := by
  have h := sum_mul_sq_le_sq_mul_sq (univ : Finset (α × ι))
    (fun i => ‖A i.1 i.2‖) (fun i => ‖B i.1 i.2‖)
  simp only [Fintype.sum_prod_type] at h
  rw [size_entries,size_entries]
  refine le_trans (pow_le_pow_left₀ (norm_nonneg _) ?_ 2) h
  rw [trace]
  refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
  simp only [diag_apply,mul_apply,conjTranspose_apply]
  exact (norm_sum_le _ _).trans_eq (by simp [norm_mul])

theorem trace_rank_part (A B : Matrix α α ℂ) :
    ‖trace (A * B)‖^2 ≤ size A * size B := by
  simpa only [conjTranspose_conjTranspose,size_adjoint] using trace_hs A Bᴴ

variable [DecidableEq α] [DecidableEq ι]

omit [DecidableEq α] in
theorem size_right (A : Matrix α ι ℂ) (B : Matrix ι ι ℂ) :
    size (A*B) ≤ ‖B‖^2 * size A := by
  classical
  have h := size_product Bᴴ Aᴴ
  rwa [← conjTranspose_mul, size_adjoint, size_adjoint, l2_opNorm_conjTranspose] at h

theorem size_clip (P : Matrix α α ℂ) (A : Matrix α ι ℂ) (hp : ‖P‖ ≤ 1) :
    size (P*A) ≤ size A :=
  (size_product _ _).trans (mul_le_of_le_one_left (size_nonneg _) (by
    exact (pow_le_pow_left₀ (norm_nonneg _) hp 2).trans_eq (one_pow 2)))

theorem compressed_bilinear (P : Matrix α α ℂ) (A B : Matrix α ι ℂ) (X : Matrix ι ι ℂ)
    (hp : ‖P‖ ≤ 1) :
    ‖trace (P*A*X*(P*B)ᴴ)‖^2 ≤ ‖X‖^2 * (size A * size B) := by
  rw [← mul_assoc]
  refine (trace_hs _ _).trans (mul_le_mul ?_ (size_clip P B hp)
    (size_nonneg _) (by have := size_nonneg A; positivity))
  exact (size_right _ _).trans (mul_le_mul_of_nonneg_left (size_clip P A hp) (sq_nonneg _))

omit [DecidableEq ι] in
theorem paired_entry (P : Matrix α α ℂ) (hp : ‖P‖ ≤ 1) (i j : α) :
    ‖P i j‖ ≤ 1 := by
  rw [← VacuumRank.entry P j i]
  refine (PiLp.norm_apply_le _ _).trans ((acting P _).trans ?_)
  simpa using hp

omit [DecidableEq ι] in
theorem measured_trace (P H : Matrix α α ℂ) (hp : ‖P‖ ≤ 1) :
    ‖trace (P*H)‖ ≤ ∑ i, ∑ j, ‖H i j‖ := by
  rw [sum_comm,trace]
  refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
  simp only [diag_apply,mul_apply]
  refine (norm_sum_le _ _).trans (sum_le_sum fun j _ => ?_)
  rw [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (paired_entry P hp i j)

#print axioms ParityRank.trace_hs
#print axioms ParityRank.trace_rank_part
#print axioms ParityRank.size_right
#print axioms ParityRank.size_clip
#print axioms ParityRank.compressed_bilinear
#print axioms ParityRank.paired_entry
#print axioms ParityRank.measured_trace

end ParityRank
end
