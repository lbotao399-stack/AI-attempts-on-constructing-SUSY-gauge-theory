import Mathlib

/-! Polynomial interpolation over the real amplitudes. The range
algebra is allowed to be noncommutative, including the free superalgebra. -/
noncomputable section
open Polynomial
namespace PhysicalSector

variable {R : Type} [Ring R] [Algebra ℂ R]

def scalarAt (R : Type) [Ring R] [Algebra ℂ R] (t : ℝ) : Polynomial R →ₐ[ℂ] R :=
  eval₂AlgHom' (AlgHom.id ℂ R) (algebraMap ℂ R t)
    (fun a => Algebra.commutes _ a |>.symm)

theorem scalarAt_formula (p : Polynomial R) (t : ℝ) :
    scalarAt R t p = ∑ j ∈ Finset.range (p.natDegree+1), (t : ℂ)^j • p.coeff j := by
  change eval _ p = _
  rw [eval_eq_sum_range]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← map_pow, ← Algebra.commutes, ← Algebra.smul_def]

theorem scalarAt_separates (p : Polynomial R)
    (h : ∀ t : ℝ, t ≠ 0 → scalarAt R t p = 0) : p = 0 := by
  ext i
  rw [coeff_zero, ← Module.forall_dual_apply_eq_zero_iff ℂ]
  intro L
  let q : ℂ[X] := ∑ j ∈ Finset.range (p.natDegree+1), C (L (p.coeff j)) * X^j
  have ev (n : ℕ) : q.eval ((n:ℂ) + 1) = 0 := by
    have a := congrArg L (h ((n:ℝ)+1) (by positivity))
    rw [scalarAt_formula, map_sum, map_zero] at a
    simpa only [q, eval_finset_sum, eval_mul, eval_C, eval_pow, eval_X, map_smul, smul_eq_mul,
      Complex.ofReal_add, Complex.ofReal_natCast, Complex.ofReal_one, mul_comm] using a
  have z : q = 0 := by
    apply q.eq_zero_of_infinite_isRoot
    refine (Set.infinite_range_of_injective (f := fun n : ℕ => (n:ℂ) + 1) ?_).mono ?_
    · intro i j e
      exact_mod_cast add_right_cancel e
    rintro _ ⟨k, rfl⟩
    exact ev k
  by_cases hi : i < p.natDegree + 1
  · have e := congrArg (fun f : ℂ[X] => f.coeff i) z
    simpa [q, finset_sum_coeff, coeff_C_mul_X_pow, hi] using e
  rw [coeff_eq_zero_of_natDegree_lt (by omega), map_zero]

theorem scalarAt_zero (p : Polynomial R) : scalarAt R 0 p = p.coeff 0 := by
  change eval (algebraMap ℂ R ((0 : ℝ) : ℂ)) p = _
  rw [Complex.ofReal_zero, map_zero, coeff_zero_eq_eval_zero]

theorem scalarAt_X (R : Type) [Ring R] [Algebra ℂ R] (t : ℝ) :
    scalarAt R t X = algebraMap ℂ R t := eval_X

theorem scalarAt_C (r : R) (t : ℝ) : scalarAt R t (C r) = r := eval_C

theorem central_substitution {ι : Type} (p : FreeAlgebra ℂ ι) (v w : ι → R)
    (h : ∀ t : ℝ, FreeAlgebra.lift ℂ (fun i => v i + w i * algebraMap ℂ R t) p = 0)
    (x : R) (hx : ∀ a, Commute a x) :
    FreeAlgebra.lift ℂ (fun i => v i + w i * x) p = 0 := by
  let P := FreeAlgebra.lift ℂ (fun i => C (v i) + C (w i) * X)
  have e (y : R) (hy : ∀ a, Commute a y) :
      (eval₂AlgHom' (AlgHom.id ℂ R) y hy).comp P =
        FreeAlgebra.lift ℂ (fun i => v i + w i * y) := by
    ext i
    simp only [P, Function.comp_apply, AlgHom.comp_apply, FreeAlgebra.lift_ι_apply, map_add, map_mul]
    change eval y (C (v i)) + eval y (C (w i)) * eval y X = _
    rw [eval_C, eval_C, eval_X]
  have z : P p = 0 := by
    refine scalarAt_separates _ fun t _ => ?_
    exact (DFunLike.congr_fun (e _ (fun a => (Algebra.commutes (R := ℂ) (A := R) t a).symm)) p).trans (h t)
  rw [← e x hx, AlgHom.comp_apply, z, map_zero]

#print axioms PhysicalSector.scalarAt
#print axioms PhysicalSector.scalarAt_formula
#print axioms PhysicalSector.scalarAt_separates
#print axioms PhysicalSector.scalarAt_zero
#print axioms PhysicalSector.scalarAt_X
#print axioms PhysicalSector.scalarAt_C
#print axioms PhysicalSector.central_substitution
end PhysicalSector
