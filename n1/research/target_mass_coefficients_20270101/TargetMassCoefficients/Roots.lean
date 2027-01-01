import TargetCenteredSusceptibility.Grid

/-! The real segment and the conjugate root needed for one step of factorization. -/

namespace TargetMassCoefficients
open Polynomial MeasureTheory Filter Paper
open scoped ComplexOrder Matrix.Norms.L2Operator Topology
noncomputable section

/-- Values on the massive real segment determine the real structure of a polynomial. -/
theorem real_segment (p : ℂ[X])
    (hp : ∀ t : ℝ, 0 < t → t ≤ 1 → 0 < p.eval (t : ℂ)) :
    p.map (starRingEnd ℂ) = p := by
  apply Polynomial.eq_of_infinite_eval_eq
  refine ((Set.Ioc_infinite (show (0 : ℝ) < 1 by norm_num)).image
    Complex.ofReal_injective.injOn).mono ?_
  rintro _ ⟨t, ht, rfl⟩
  change eval (t : ℂ) _ = eval (t : ℂ) _
  have h := Polynomial.eval_map_apply (p := p) (starRingEnd ℂ) (t : ℂ)
  rw [Complex.conj_ofReal, Complex.conj_eq_iff_im.mpr
    (Complex.nonneg_iff.mp (hp t ht.1 ht.2).le).2.symm] at h
  exact h

/-- A nonzero imaginary root gives two distinct factors. -/
theorem pair_dvd (p : ℂ[X]) (z : ℂ) (hz : p.IsRoot z) (hne : z ≠ 0)
    (hi : z.re = 0) (hc : p.map (starRingEnd ℂ) = p) :
    X ^ 2 + C ((z.im : ℂ) ^ 2) ∣ p := by
  have hn : (starRingEnd ℂ) z = -z := by apply Complex.ext <;> simp [hi]
  have hr := Polynomial.eval_map_apply (p := p) (starRingEnd ℂ) z
  rw [hn, hc, show eval z p = 0 from hz, map_zero] at hr
  obtain ⟨q, hq⟩ := Polynomial.dvd_iff_isRoot.mpr hz
  rw [hq, eval_mul, eval_sub, eval_X, eval_C] at hr
  have hdiff : -z - z ≠ 0 := by
    intro h
    apply hne
    linear_combination (-1/2 : ℂ) * h
  obtain ⟨r, h⟩ := Polynomial.dvd_iff_isRoot.mpr (show IsRoot q (-z) from
    (mul_eq_zero.mp hr).resolve_left hdiff)
  have hz2 : - z ^ 2 = (z.im : ℂ) ^ 2 := by
    apply Complex.ext <;> simp [pow_two, hi]
  refine ⟨r, ?_⟩
  rw [hq, h, ← mul_assoc, ← hz2, map_neg, map_neg, map_pow]
  ring

end
end TargetMassCoefficients

#print axioms TargetMassCoefficients.real_segment
#print axioms TargetMassCoefficients.pair_dvd
