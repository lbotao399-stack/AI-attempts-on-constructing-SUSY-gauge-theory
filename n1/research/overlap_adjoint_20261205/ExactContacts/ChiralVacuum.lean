import ExactContacts.SourceBlock
import ExactContacts.SpinRank

/-!
# Real one-chirality vacuum weights and their finite differences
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

def boostedVac (D : Op n) (z : ℝ) {k : ℕ} (l : Fin k → Slot n) :=
  magnitude (oneSided D (boosted z l))

def chiralDifference (D : Op n) (z : ℝ) (p q : Point n) :=
  boostedVac D z (doubleRows p q) - boostedVac D z (singleRows p) -
  boostedVac D z (singleRows q) + boostedVac D z Fin.elim0

theorem boosted_value (g : GW D chir) (w : Balanced D) (a : PureKernel D)
    {z : ℝ} (u : 0 ≤ z) {k : ℕ} {l : Fin k → Slot n} {b : ℝ}
    (t : 0 ≤ b) (h : (1 + (zeroProjection D).submatrix l l).det = (b:ℂ)^2) :
    boostedVac D z l = z^nullity D * b * complement D := by
  rw [boostedVac,magnitude,boosted_det g w a,h,mul_comm 2,pow_mul,norm_mul,norm_mul,
    norm_pow,norm_pow,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg u,
    Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg t,← mul_pow,Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq (by positivity)]
  rfl

theorem boosted_zero (g : GW D chir) (a : ¬ PureKernel D) (z : ℝ)
    {k : ℕ} (l : Fin k → Slot n) : boostedVac D z l = 0 := by
  rw [boostedVac,magnitude,chiral_zero g (boosted_right _ _) a,norm_zero,Real.sqrt_zero]

theorem chiralDifference_zero (g : GW D chir) (a : ¬ PureKernel D) (z : ℝ) (p q : Point n) :
    chiralDifference D z p q = 0 := by simp [chiralDifference,boosted_zero g a]

variable (g : GW D chir) (r : Reachable D) (a : PureKernel D) {z : ℝ} (u : 0 ≤ z)
include g r a u

theorem boosted_empty : boostedVac D z Fin.elim0 = z^nullity D * complement D := by
  rw [boosted_value g r.cross a u (b:=1) zero_le_one,mul_one]
  rw [Matrix.det_fin_zero,Complex.ofReal_one,one_pow]

theorem boosted_single (p : Point n) :
    boostedVac D z (singleRows p) = z^nullity D *
      (1 + (zeroProjection D (first p) (first p)).re) * complement D := by
  refine boosted_value g r.cross a u (add_nonneg zero_le_one (lever_bound _ _).1) ?_
  rw [r.single_block,Complex.ofReal_add,Complex.ofReal_one,diagonal_real]

theorem boosted_double (p q : Point n) :
    boostedVac D z (doubleRows p q) = z^nullity D *
      (1 + (zeroProjection D (first p) (first p)).re + (zeroProjection D (first q) (first q)).re +
        (minor (zeroProjection D) p q).re) * complement D := by
  refine boosted_value g r.cross a u (add_nonneg (add_nonneg (add_nonneg zero_le_one
    (lever_bound _ _).1) (lever_bound _ _).1) (r.positive p q).1) ?_
  rw [r.double_block,Complex.ofReal_add,Complex.ofReal_add,Complex.ofReal_add,
    Complex.ofReal_one,diagonal_real,diagonal_real,r.minor_real]

theorem chiralDifference_eq (p q : Point n) :
    chiralDifference D z p q = z^nullity D * (complement D * (minor (zeroProjection D) p q).re) := by
  rw [chiralDifference,boosted_double g r a u,boosted_single g r a u,boosted_single g r a u,
    boosted_empty g r a u]
  ring

end

end ExactContacts.Marked
