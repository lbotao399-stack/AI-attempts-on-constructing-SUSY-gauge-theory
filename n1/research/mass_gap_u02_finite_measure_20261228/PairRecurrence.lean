import XuGap.LastRows

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Finset XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.OriginalMeasure

/-!
# Reconstruct a lower coefficient by summing over two additional rows
-/

variable {N k : ℕ} [NeZero N] (A : Kernel N) (f : Rows N k)

theorem resolve_row (j : Fin k) :
    ∑ b, f j b * orderedWord N k A (Function.update f j (basisRow b)) =
      orderedWord N k A f := by
  have h := cofactor_eval A f j (f j)
  rw [Function.update_eq_self] at h
  simpa only [dotProduct,cofactor,mul_comm] using h

theorem restore_pair (s : Skew A) :
    ∑ b, orderedWord N (k+2) A (appendRows f (basisRow b) (A b)) =
      ((N:ℂ) - k) * orderedWord N k A f := by
  simp_rw [ordered_contact_all A f s]
  rw [sum_sub_distrib,sum_comm (s := (univ : Finset (Fin N))) (t := (univ : Finset (Fin k)))]
  simp only [resolve_row,basisRow,ite_true,one_mul,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul,sub_mul]

theorem next_expand (u v : Row N) :
    orderedWord N (k+2) A (appendRows f u v) =
      ∑ i, u i * orderedWord N (k+2) A (appendRows f (basisRow i) v) := by
  have h := row_eval (nextFunctional A f v) u
  simpa only [dotProduct,apply_next,mul_comm] using h.symm

theorem last_combine (u d : Row N) (B : Kernel N) :
    ∑ b, d b * orderedWord N (k+2) A (appendRows f u (B b)) =
      orderedWord N (k+2) A (appendRows f u (d ᵥ* B)) := by
  rw [← apply_last,Matrix.vecMul_eq_sum,map_sum]
  simp only [map_smul,apply_last,smul_eq_mul]

theorem transport_pair (T B : Kernel N) :
    ∑ b, orderedWord N (k+2) A (appendRows f (T b) (B b)) =
      ∑ i, orderedWord N (k+2) A (appendRows f (basisRow i) ((Tᵀ * B) i)) := by
  simp_rw [next_expand A f (T _)]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  exact last_combine A f (basisRow i) (Tᵀ i) B

#print axioms XuGap.OriginalMeasure.resolve_row
#print axioms XuGap.OriginalMeasure.restore_pair
#print axioms XuGap.OriginalMeasure.next_expand
#print axioms XuGap.OriginalMeasure.last_combine
#print axioms XuGap.OriginalMeasure.transport_pair

end XuGap.OriginalMeasure
