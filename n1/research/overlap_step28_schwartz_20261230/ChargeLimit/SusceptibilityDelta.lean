import ChargeLimit.CenterRow
import ChargeLimit.CenterForm
import ChargeLimit.ScalarBilinear
import ChargeLimit.ScalarScale

/-! The quadratic source is the symplectic form itself. A contracted
right derivative of an arbitrary power removes one factor. -/
noncomputable section
open Paper
open scoped Matrix
namespace ChargeLimit.Susceptibility
open ScalarMass (scalar moment pairsCount)
open Center (undo convertRaw delta append)
open Contact (C turn)
variable {N : ℕ+} {j : ℕ} {X : Grassmann N} {p q : Component N}

lemma rank (N : ℕ+) : (pairsCount N:ℝ) = 6 * (N:ℝ)^4 := by
  simp [pairsCount,Paper.Lattice,ZMod.card]
  ring

lemma trace (N : ℕ+) : (1/2:ℂ) * Matrix.trace (1 : FieldOp N) = pairsCount N := by
  rw [Matrix.trace_one,ScalarMass.size_eq]
  push_cast
  ring

lemma root (p : Component N) : delta p (scalar N) = -gluino p := by
  have he := Center.form_delta (D:=1) (by rw [Matrix.mul_one]; exact charge_transpose) p
  rw [Matrix.mul_one] at he
  simpa [scalar,Center.row,Matrix.one_apply,ite_smul] using he

theorem remove (p : Component N) (j : ℕ) :
    delta p (scalar N ^ (j+1)) = -((j+1:ℕ):ℂ) • (scalar N ^ j * gluino p) := by
  have h : delta p (scalar N ^ (j+1)) =
      ((j+1:ℕ):ℂ) • (scalar N ^ j * delta p (scalar N)) := by
    rw [Center.delta_eq,Center.delta_eq]
    simp only [scalar,deriv_power,deriv_form,Finset.mul_sum,Finset.smul_sum,mul_smul_comm,
      smul_smul]
    exact Finset.sum_congr rfl fun q _ => by rw [mul_comm]
  rw [h,root,mul_neg,smul_neg,neg_smul]

lemma remove_all (p : Component N) (j : ℕ) :
    delta p (scalar N ^ j) = -(j:ℂ) • (scalar N ^ (j-1) * gluino p) := by
  cases j with
  | zero => simp [Center.delta_one]
  | succ i => exact remove p i

end ChargeLimit.Susceptibility
