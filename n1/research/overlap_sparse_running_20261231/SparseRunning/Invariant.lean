import SparseRunning.Triangle

/-! The unordered span contains the identity even in dimension zero. The one extra power on its boundary reduces by the common polynomial. -/

noncomputable section

open Filter Topology Set MeasureTheory Function
open scoped ENNReal
open LatticeDag LatticeDag.Flow

namespace SparseRunning

set_option synthInstance.maxHeartbeats 120000

variable {d : ℕ} (m : Fin d → Fin d → ℂ)

theorem contained {a b : ℕ} (ha : a ≤ d) (hb : b ≤ d) :
    pairOp m a b ∈ space m := by
  have one (k : ℕ) (hk : k < d) : pairOp m k b ∈ space m := by
    rcases hb.eq_or_lt with rfl|h
    · rw [exchange]
      exact boundary m _ fun j hj => inside m hj hk
    · exact inside m hk h
  rcases ha.eq_or_lt with rfl|h
  · exact boundary m _ one
  · exact one _ h

theorem unit_in : (1 : Table d →L[ℂ] Table d) ∈ space m := by
  have z := contained m (Nat.zero_le d) (Nat.zero_le d)
  have y := Submodule.smul_mem (space m) ((2:ℂ)⁻¹) z
  simpa only [pairOp, pow_zero, one_mul, ← two_smul ℂ, inv_smul_smul₀ (two_ne_zero : (2:ℂ) ≠ 0)] using y

theorem sym_step {A : Type*} [Ring A] {L R : A} (eq : Commute L R) (a b : ℕ) :
    (L^a * R^b + L^b * R^a) * (-(L + R)) =
      -((L^(a+1) * R^b + L^b * R^(a+1)) + (L^a * R^(b+1) + L^(b+1) * R^a)) := by
  have h (k : ℕ) : R ^ k * L = L * R ^ k := (eq.symm.pow_left k).eq
  simp only [mul_neg, add_mul, mul_add, pow_succ, mul_assoc, h]
  abel

theorem product_step (a b : ℕ) :
    pairOp m a b * (-(left m + right m)) =
      -(pairOp m (a+1) b + pairOp m a (b+1)) :=
  sym_step (separate m) a b

theorem invariant : ∀ A ∈ space m, A * (-(left m + right m)) ∈ space m := by
  intro A ha
  induction ha using Submodule.span_induction with
  | mem A ha =>
    obtain ⟨p,rfl⟩ := ha
    unfold member
    rw [product_step]
    exact (space m).neg_mem ((space m).add_mem
      (contained m p.val.1.isLt p.val.2.isLt.le)
      (contained m p.val.1.isLt.le p.val.2.isLt))
  | zero => rw [zero_mul]; exact (space m).zero_mem
  | add _ _ _ _ h1 h2 => rw [add_mul]; exact (space m).add_mem h1 h2
  | smul c v _ h =>
    have e : (c • v) * (-(left m + right m)) = c • (v * (-(left m + right m))) := by
      ext x p
      rfl
    rw [e]
    exact (space m).smul_mem _ h

end SparseRunning

#print axioms SparseRunning.contained
#print axioms SparseRunning.unit_in
#print axioms SparseRunning.sym_step
#print axioms SparseRunning.product_step
#print axioms SparseRunning.invariant
