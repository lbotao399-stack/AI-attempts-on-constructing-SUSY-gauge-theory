import ExactContacts.SpinMinor

/-!
# The two-mark minor is zero below rank four
-/

noncomputable section
open scoped InnerProductSpace Matrix ComplexConjugate ContDiff
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure XuGap.OriginalMeasure.Occupied
open LatticeGap LatticeGap.Xi
namespace ExactContacts.Marked

variable {n : ℕ} [NeZero n]

open MeasureTheory Filter Topology

open Matrix
omit [NeZero n] in
section

variable {D : Op n}

theorem projected_rank {k : ℕ} (l : Fin k → Slot n)
    (e : ((zeroProjection D).submatrix l l).det ≠ 0) : k ≤ nullity D := by
  have u := Matrix.rank_of_isUnit _ ((Matrix.isUnit_iff_isUnit_det _).mpr
    (isUnit_iff_ne_zero.mpr e))
  rw [zeroProjection,Matrix.submatrix_mul _ _ l id l Function.bijective_id,Fintype.card_fin] at u
  rw [←u]
  refine (Matrix.rank_mul_le_left _ _).trans ?_
  simpa using Matrix.rank_le_card_width ((frame D).submatrix l id)

theorem Reachable.rank_needed (r : Reachable D) {p q : Point n}
    (v : minor (zeroProjection D) p q ≠ 0) : 4 ≤ nullity D := by
  apply projected_rank (doubleRows p q)
  have e := r.block p q 0
  rw [zero_smul,zero_add,zero_pow (by decide : (2:ℕ) ≠ 0),zero_mul,zero_add,zero_add] at e
  rw [e]
  exact pow_ne_zero _ v

def singleRows (p : Point n) : Fin 2 → Slot n := ![first p,second p]

theorem Reachable.single_block (r : Reachable D) (p : Point n) :
    (1 + (zeroProjection D).submatrix (singleRows p) (singleRows p)).det =
      (1 + zeroProjection D (first p) (first p))^2 := by
  simp [Matrix.det_fin_two,Matrix.one_apply,singleRows,r.vanish,r.vanish',r.opposed,sq]

theorem Reachable.double_block (r : Reachable D) (p q : Point n) :
    (1 + (zeroProjection D).submatrix (doubleRows p q) (doubleRows p q)).det =
      (1 + zeroProjection D (first p) (first p) + zeroProjection D (first q) (first q) +
        minor (zeroProjection D) p q)^2 := by
  simpa only [one_smul,one_mul,one_pow,add_assoc] using r.block p q 1

open scoped ComplexOrder in
theorem diagonal_real (D : Op n) (i : Slot n) :
    ((zeroProjection D i i).re : ℂ) = zeroProjection D i i := by
  have e := Matrix.posSemidef_conjTranspose_mul_self (zeroProjection D)
  rw [projection_star,projection_sq] at e
  exact Complex.ext rfl (Complex.nonneg_iff.mp (diag_nonneg e i)).2

theorem Reachable.minor_real (r : Reachable D) (p q : Point n) :
    ((minor (zeroProjection D) p q).re : ℂ) = minor (zeroProjection D) p q :=
  Complex.ext rfl (r.positive p q).2

end

end ExactContacts.Marked
