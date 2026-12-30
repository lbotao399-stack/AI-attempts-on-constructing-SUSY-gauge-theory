import PhysicalSector.JetCoefficient

/-! Word length gives the filtration by powers of the common real amplitude.
The potential in every commutator is scaled before taking a coefficient. -/
noncomputable section
open LatticeGap Polynomial
namespace PhysicalSector

def lengthSpace (k : ℕ) : Submodule ℂ Raw :=
  Submodule.span ℂ {p | ∃ l : List Factor, l.length = k ∧ p = word l}

theorem split_word (Φ : Smooth) (t : ℝ) (l : List Factor) :
    (scaleField Φ t).value (word l) =
      (t:ℂ)^l.length • FreeAlgebra.lift ℂ (stripped Φ t) (word l) := by
  induction l with
  | nil => simp [word]
  | cons b l ih =>
    rw [show word (b :: l) = FreeAlgebra.ι ℂ b * word l by simp [word],
      map_mul, ih, map_mul, Smooth.value, FreeAlgebra.lift_ι_apply, split_factor,
      FreeAlgebra.lift_ι_apply, List.length_cons, pow_succ', smul_mul_smul_comm]

theorem split_length (Φ : Smooth) (t : ℝ) {p : Raw} {k : ℕ} (hp : p ∈ lengthSpace k) :
    (scaleField Φ t).value p = (t:ℂ)^k • scalarAt _ t (wordPolynomial Φ p) := by
  rw [← AlgHom.comp_apply, wordPolynomial_eval]
  induction hp using Submodule.span_induction with
  | mem p h =>
    obtain ⟨l, rfl, rfl⟩ := h
    exact split_word Φ t l
  | zero => rw [map_zero, map_zero, smul_zero]
  | add _ _ _ _ ih jh => rw [map_add, map_add, ih, jh, smul_add]
  | smul c p _ ih => rw [map_smul, map_smul, ih, smul_comm]

set_option maxHeartbeats 600000 in
theorem leading_jet {N : ℕ} (p : Fin (N+1) → Raw) (hp : ∀ j, p j ∈ lengthSpace j.val)
    (k : Fin (N+1)) (hk : ∀ j, j < k → p j = 0)
    (h : ∀ Φ : Smooth, Φ.Free → Φ.value (∑ j, p j) = 0)
    (Φ : Smooth) (hf : Φ.Free) :
    FreeAlgebra.lift ℂ (stripped Φ 0) (p k) = 0 := by
  let q : Polynomial (Smooth.Grassmann Φ.size) :=
    ∑ j, X^(j.val-k.val) * wordPolynomial Φ (p j)
  have hq : q = 0 := by
    refine scalarAt_separates q fun t ht => ?_
    have ha : (t:ℂ)^k.val • scalarAt _ t q = (scaleField Φ t).value (∑ j, p j) := by
      unfold q
      rw [map_sum, Finset.smul_sum, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rcases lt_or_ge j k with hj | hj
      · rw [hk _ hj, map_zero, mul_zero, map_zero, smul_zero, map_zero]
      rw [split_length Φ t (hp j), map_mul, map_pow, scalarAt_X, ← map_pow,
        ← Algebra.smul_def, smul_smul, ← pow_add, Nat.add_sub_of_le hj]
    rw [h _ (scaleField_free hf t)] at ha
    exact (smul_eq_zero.mp ha).resolve_left (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr ht))
  have hz := congrArg (scalarAt _ 0) hq
  unfold q at hz
  rw [map_zero, map_sum, Finset.sum_eq_single k] at hz
  · rw [Nat.sub_self, pow_zero, one_mul, ← AlgHom.comp_apply, wordPolynomial_eval] at hz
    exact hz
  · intro j _ hj
    rcases lt_or_gt_of_ne hj with hlt | hlt
    · rw [hk _ hlt, map_zero, mul_zero, map_zero]
    rw [map_mul, map_pow, scalarAt_X, Complex.ofReal_zero, map_zero,
      zero_pow (Nat.sub_ne_zero_of_lt hlt), zero_mul]
  · simp

#print axioms PhysicalSector.lengthSpace
#print axioms PhysicalSector.split_word
#print axioms PhysicalSector.split_length
#print axioms PhysicalSector.leading_jet
end PhysicalSector
