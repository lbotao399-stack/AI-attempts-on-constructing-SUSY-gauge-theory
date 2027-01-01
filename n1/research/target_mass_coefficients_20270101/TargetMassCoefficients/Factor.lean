import TargetMassCoefficients.Roots

/-! A positive factor can be removed without choosing phases for a list of roots. -/

namespace TargetMassCoefficients
open Polynomial MeasureTheory Filter Paper
open scoped ComplexOrder Matrix.Norms.L2Operator Topology
noncomputable section

/-- Strip either one zero root or a conjugate pair. -/
theorem strip (p : ℂ[X]) (hp : ∀ t : ℝ, 0 < t → t ≤ 1 → 0 < p.eval (t : ℂ))
    (hi : ∀ z, IsRoot p z → z.re = 0) (hd : p.natDegree ≠ 0) :
    ∃ f : ℂ[X], f ∣ p ∧ 0 < f.natDegree ∧ (∀ n, 0 ≤ f.coeff n) ∧
      ∀ t : ℝ, 0 < t → t ≤ 1 → 0 < f.eval (t : ℂ) := by
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_root p
    (fun h => hd (by simp [natDegree, h]))
  by_cases h : z = 0
  · subst z
    refine ⟨X, by simpa using Polynomial.dvd_iff_isRoot.mpr hz, by simp, ?_, ?_⟩
    · intro n
      rw [coeff_X]
      split <;> simp
    · intro t ht _
      simpa [Complex.pos_iff] using ht
  refine ⟨X ^ 2 + C ((z.im : ℂ) ^ 2),
    pair_dvd p z hz h (hi z hz) (real_segment p hp), by rw [natDegree_X_pow_add_C]; decide, ?_, ?_⟩
  · intro n
    rw [coeff_add, coeff_X_pow, coeff_C]
    apply add_nonneg
    · split <;> simp
    · split
      · rw [← Complex.ofReal_pow, Complex.nonneg_iff]
        exact ⟨sq_nonneg _, rfl⟩
      · exact le_rfl
  · intro t ht _
    rw [eval_add, eval_pow, eval_X, eval_C, ← Complex.ofReal_pow, ← Complex.ofReal_pow,
      ← Complex.ofReal_add, Complex.pos_iff]
    exact ⟨add_pos_of_pos_of_nonneg (sq_pos_of_pos ht) (sq_nonneg z.im), rfl⟩

/-- Removing a strictly positive real factor preserves strict positivity. -/
theorem residual_pos {x y : ℂ} (hx : 0 < x) (hp : 0 < x * y) : 0 < y := by
  obtain ⟨rx, ix⟩ := Complex.pos_iff.mp hx
  simp only [Complex.pos_iff, Complex.mul_re, Complex.mul_im, ← ix, zero_mul,
    sub_zero, add_zero] at hp
  exact Complex.pos_iff.mpr ⟨pos_of_mul_pos_right hp.1 rx.le,
    ((mul_eq_zero.mp hp.2.symm).resolve_left rx.ne').symm⟩

end
end TargetMassCoefficients

#print axioms TargetMassCoefficients.strip
#print axioms TargetMassCoefficients.residual_pos
