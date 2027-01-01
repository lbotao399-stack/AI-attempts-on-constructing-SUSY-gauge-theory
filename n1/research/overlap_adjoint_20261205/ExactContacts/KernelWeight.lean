import ExactContacts.KernelSum

/-!
# Exact first marginal of the two-mark determinant

The total is two for ordered pairs of site-colour points.
The diagonal is identically zero.
-/

noncomputable section
open Filter Topology
open scoped Matrix ComplexConjugate
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure XuGap.OriginalMeasure.Occupied
open LatticeGap LatticeGap.Xi
namespace ExactContacts.Marked

variable {n : ℕ} [NeZero n]

open scoped ComplexOrder
omit [NeZero n] in
section
variable {D : Op n}

theorem marginal (r : Reachable D) (a : FourPositive D) (p : Point n) :
    (∑ q : Point n, minor (zeroProjection D) p q) =
      zeroProjection D (first p) (first p) := by
  have z : ∑ i, zeroProjection D (first p) i * zeroProjection D i (first p) =
      zeroProjection D (first p) (first p) := by
    rw [← Matrix.mul_apply,projection_sq]
  rw [sum_positive _ (fun i b => by rw [a.no_negative b,mul_zero])] at z
  simp only [Finset.sum_add_distrib] at z
  rw [Finset.sum_congr rfl (fun q _ => r.symm p q)]
  simp only [minor,Finset.sum_sub_distrib,← Finset.sum_mul,trace_two r a]
  linear_combination -z

theorem all_minors (r : Reachable D) (a : FourPositive D) :
    (∑ p : Point n, ∑ q : Point n, minor (zeroProjection D) p q) = 2 := by
  simp only [marginal r a,trace_two r a]

theorem lever_bound (D : Op n) (i : Slot n) :
    0 ≤ (zeroProjection D i i).re ∧ (zeroProjection D i i).re ≤ 1 := by
  have h := Matrix.posSemidef_conjTranspose_mul_self (zeroProjection D)
  rw [projection_star,projection_sq] at h
  have b := Matrix.posSemidef_conjTranspose_mul_self (1 - zeroProjection D)
  rw [Matrix.conjTranspose_sub,Matrix.conjTranspose_one,projection_star,sub_mul,one_mul,mul_sub,
    projection_sq,mul_one,sub_self,sub_zero] at b
  have t := (Complex.nonneg_iff.mp (diag_nonneg b i)).1
  rw [Matrix.sub_apply,Matrix.one_apply_eq,Complex.sub_re,Complex.one_re] at t
  exact ⟨(Complex.nonneg_iff.mp (diag_nonneg h i)).1,sub_nonneg.mp t⟩

end

end ExactContacts.Marked
