import XuGap.Sprint14Shift
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Ring

/-! At a full-rank site the sum over equal frame choices is a
completeness relation, not an additional independent average. -/
namespace XuGap.Sprint14

open Matrix
noncomputable section

/-- Applied with T c d an ordered pair of spin letters of colors c,d.
The site and the two profiles are held fixed throughout. -/
theorem frameSum {V : Type*} [AddCommGroup V] [Module ℝ V]
    (h : Matrix (Fin 3) (Fin 3) ℝ) (hh : hᵀ * h = 1)
    (T : Fin 3 → Fin 3 → V) :
    (∑ k, ∑ c, ∑ d, (h k c * h k d) • T c d) = ∑ c, T c c := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.sum_comm]
  have pair (d) : ∑ k, (h k c * h k d) • T c d =
      (if c = d then (1 : ℝ) else 0) • T c d := by
    rw [← Finset.sum_smul]
    change ((hᵀ * h) c d) • T c d = _
    rw [hh, Matrix.one_apply]
  simp [pair, ite_smul]

abbrev Spin := Fin 4

/-- Spin rows U = (C⁻¹)ᵀ B_N, before the final contraction with ψ. -/
def wedge (U : Matrix Spin Spin ℂ) (α β i j : Spin) :=
  U α i * U β j - U β i * U α j

theorem wedgeFlip (U : Matrix Spin Spin ℂ) (α β i j : Spin) :
    wedge U α β j i = -wedge U α β i j := by
  unfold wedge
  ring

/-- Reading the two right-inverse columns recovers the original ordered
directions. No inverse of the overlap or of a sampled vacuum is used. -/
theorem wedgeRead (U W : Matrix Spin Spin ℂ) (hw : U * W = 1)
    (α β : Spin) (hab : α ≠ β) :
    (∑ i, ∑ j, wedge U α β i j * (W i α * W j β)) = 1 := by
  have e (i j : Spin) : wedge U α β i j * (W i α * W j β) =
      (U α i * W i α) * (U β j * W j β) - (U β i * W i α) * (U α j * W j β) := by
    unfold wedge
    ring
  simp only [e, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
  change (U * W) α α * (U * W) β β - (U * W) β α * (U * W) α β = 1
  simp [hw, Matrix.one_apply, hab]

/-- The ordered x=y split polynomial survives antisymmetrization. -/
theorem survivingMinor (U W : Matrix Spin Spin ℂ) (hw : U * W = 1)
    (α β : Spin) (hab : α ≠ β) :
    ∃ i j, i ≠ j ∧ wedge U α β j i - wedge U α β i j ≠ 0 := by
  by_contra! h
  have z (i j : Spin) : wedge U α β i j = 0 := by
    by_cases hij : i = j
    · subst j
      unfold wedge
      ring
    have t := h i j hij
    rw [wedgeFlip] at t
    have t' : (2 : ℂ) * wedge U α β i j = 0 := by
      rw [two_mul]
      exact neg_eq_iff_add_eq_zero.mp (sub_eq_zero.mp t)
    exact (mul_eq_zero.mp t').resolve_left (by norm_num)
  have e := wedgeRead U W hw α β hab
  simp [z] at e

end

end XuGap.Sprint14

#print axioms XuGap.Sprint14.frameSum
#print axioms XuGap.Sprint14.wedgeFlip
#print axioms XuGap.Sprint14.wedgeRead
#print axioms XuGap.Sprint14.survivingMinor
