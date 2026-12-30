import LatticeDag.Exchange
import XuGap.ActualU2OrderedSourceCongruence

/-!
# Change of variables in the Berezin integral

A signed relabelling of the slots, `ψ_i ↦ s_i ψ_{e i}`, multiplies the ordered integral of U01 by one number, the
determinant of the substitution. The number does not depend on the matrix in the weight or on the observable, so it
drops out of every normalized expectation.
-/

open XuGap.ActualFiniteSU2OverlapU01 LatticeGap LatticeDag.Exchange
open scoped Matrix BigOperators
noncomputable section
namespace LatticeMove

/-- The congruence rule of U02, for every length of the word. -/
theorem orderedWord_congr {N k : ℕ} (A T : Matrix (Fin N) (Fin N) ℂ) (f : Fin k → Fin N → ℂ) :
    orderedWord N k (Tᵀ * A * T) (fun j => f j ᵥ* T) = T.det * orderedWord N k A f := by
  by_cases h : k ≤ N ∧ (N - k) % 2 = 0
  · obtain ⟨r, hr⟩ : ∃ r, N = k + r * 2 := ⟨(N - k) / 2, by omega⟩
    subst hr
    exact XuGap.ActualU2OrderedSourceCongruence.actual_orderedWord_congr k r A T f
  · unfold orderedWord
    by_cases hN : N = 0
    · have hk : k ≠ 0 := by omega
      simp [hN, hk]
    · simp [hN, h]

/-- The ordered word is linear in each row. -/
theorem orderedWord_smul {N k : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) (c : Fin k → ℂ) (g : Fin k → Fin N → ℂ) :
    orderedWord N k A (fun j => c j • g j) = (∏ j, c j) * orderedWord N k A g := by
  unfold orderedWord
  by_cases hN : N = 0
  · by_cases hk : k = 0
    · subst hk; simp [hN]
    · simp [hN, hk]
  by_cases h : k ≤ N ∧ (N - k) % 2 = 0
  · simp only [hN, h, dif_neg, not_false_eq_true, and_self, if_true]
    rw [← mul_div_assoc, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun π _ => ?_
    simp only [Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib]
    ring
  · simp [hN, h]

/-- The length of a word may be written in two ways. -/
theorem orderedWord_cast {N k k' : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) (hk : k' = k) (g : Fin k → Fin N → ℂ)
    (g' : Fin k' → Fin N → ℂ) (hg : ∀ j, g' j = g (Fin.cast hk j)) : orderedWord N k' A g' = orderedWord N k A g := by
  subst hk; congr 1; funext j; exact hg j

variable {n : ℕ}

/-- The matrix of the substitution. -/
def subMatrix (e : Slot n ≃ Slot n) (s : Slot n → ℂ) : Op n := fun i j => if j = e i then s i else 0

/-- The substitution on words. -/
def subst (e : Slot n ≃ Slot n) (s : Slot n → ℂ) : Obs n →ₐ[ℂ] Obs n :=
  FreeAlgebra.lift ℂ fun i => s i • FreeAlgebra.ι ℂ (e i)

/-- The Jacobian. -/
def jac (e : Slot n ≃ Slot n) (s : Slot n → ℂ) : ℂ := (orderedMatrix (subMatrix e s)).det

theorem subMatrix_det (e : Slot n ≃ Slot n) (s : Slot n → ℂ) :
    (subMatrix e s).det = ((Equiv.Perm.sign e : ℤ) : ℂ) * ∏ i, s i := by
  have : subMatrix e s = Matrix.diagonal s * (Equiv.toPEquiv e).toMatrix := by
    ext i j
    rw [Matrix.diagonal_mul]
    simp [subMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, eq_comm]
  rw [this, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_permutation, mul_comm]

theorem jac_ne_zero (e : Slot n ≃ Slot n) {s : Slot n → ℂ} (hs : ∀ i, s i ≠ 0) : jac e s ≠ 0 := by
  have : jac e s = (subMatrix e s).det := Matrix.det_submatrix_equiv_self (slotOrder n).symm (subMatrix e s)
  rw [this, subMatrix_det]
  refine mul_ne_zero ?_ (Finset.prod_ne_zero_iff.2 fun i _ => hs i)
  rcases Int.units_eq_one_or (Equiv.Perm.sign e) with h | h <;> simp [h]

theorem ordered_congr (M' : Op n) (T : Op n) :
    orderedMatrix (Tᵀ * M' * T) = (orderedMatrix T)ᵀ * orderedMatrix M' * orderedMatrix T := by
  change (Tᵀ * M' * T).submatrix _ _ = (T.submatrix _ _)ᵀ * M'.submatrix _ _ * T.submatrix _ _
  rw [Matrix.transpose_submatrix, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]

variable [NeZero n]

theorem subst_mon (e : Slot n ≃ Slot n) (s : Slot n → ℂ) (l : List (Slot n)) :
    subst e s (mon l) = (l.map s).prod • mon (l.map e) := by
  induction l with
  | nil => simp [mon_nil]
  | cons i l ih =>
    rw [mon_cons, map_mul, ih, subst, FreeAlgebra.lift_ι_apply, List.map_cons, List.map_cons, List.prod_cons, mon_cons,
      smul_mul_smul_comm]

/-- **Change of variables.** -/
theorem berezinOf_subst (e : Slot n ≃ Slot n) (s : Slot n → ℂ) {M M' : Op n}
    (h : ∀ i j, M (e i) (e j) = s i * s j * M' i j) (x : Obs n) :
    berezinOf M (subst e s x) = jac e s * berezinOf M' x := by
  have hT : M = (subMatrix e s)ᵀ * M' * subMatrix e s := by
    ext a b
    obtain ⟨i, rfl⟩ := e.surjective a
    obtain ⟨j, rfl⟩ := e.surjective b
    rw [h, Matrix.mul_apply, Finset.sum_eq_single j, Matrix.mul_apply, Finset.sum_eq_single i]
    · simp [subMatrix]; ring
    · intro c _ hc
      simp [subMatrix, hc.symm]
    · simp
    · intro c _ hc
      simp [subMatrix, hc.symm]
    · simp
  induction mem_mon x using Submodule.span_induction with
  | zero => simp
  | add x y _ _ h h' => rw [map_add, map_add, map_add, h, h', mul_add]
  | smul c x _ h => rw [map_smul, map_smul, map_smul, h]; simp only [smul_eq_mul]; ring
  | mem x hx =>
    obtain ⟨l, rfl⟩ := hx
    rw [subst_mon, map_smul, berezinOf_mon, berezinOf_mon, hT, ordered_congr]
    have key := orderedWord_congr (orderedMatrix M') (orderedMatrix (subMatrix e s))
      (fun (j : Fin l.length) i => if (slotOrder n).symm i = l.get j then (1 : ℂ) else 0)
    rw [show jac e s = (orderedMatrix (subMatrix e s)).det from rfl, ← key]
    have row : ∀ j : Fin l.length, (fun i => if (slotOrder n).symm i = l.get j then (1 : ℂ) else 0) ᵥ*
        orderedMatrix (subMatrix e s) = s (l.get j) • fun i => if (slotOrder n).symm i = e (l.get j) then (1 : ℂ) else 0 := by
      intro j
      funext i
      rw [Matrix.vecMul, dotProduct, Finset.sum_eq_single (slotOrder n (l.get j))]
      · simp [orderedMatrix, subMatrix]
      · intro b _ hb
        rw [if_neg, zero_mul]
        intro q; exact hb (by rw [← q, Equiv.apply_symm_apply])
      · simp
    simp only [row]
    set A := (orderedMatrix (subMatrix e s))ᵀ * orderedMatrix M' * orderedMatrix (subMatrix e s)
    rw [orderedWord_smul]
    have p : ∏ j : Fin l.length, s (l.get j) = (l.map s).prod := by
      rw [← List.prod_ofFn]; congr 1; exact (List.ofFn_getElem_eq_map l s)
    rw [p, smul_eq_mul]
    congr 1
    exact orderedWord_cast _ (List.length_map _) _ _ fun j => by funext i; simp

end LatticeMove
