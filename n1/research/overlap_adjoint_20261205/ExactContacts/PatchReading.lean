import ExactContacts.EvenReading
import ExactContacts.FoldedLower

/-!
# The physical source on a whole magnetic patch

The normalized reading is estimated first, before paying for
the complementary determinant or the volume of the patch.
-/

noncomputable section
open scoped InnerProductSpace Matrix ComplexConjugate ContDiff
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure XuGap.OriginalMeasure.Occupied
open LatticeGap LatticeGap.Xi XuGap.MagneticGrid XuGap.MagneticFock947
namespace ExactContacts.Marked

variable {n : ℕ} [NeZero n]

open MeasureTheory Filter Topology

variable {P : Programme} {X : Xi.Auxiliary P} {f g : GoT.Test} {R : ℝ} {M : ℕ}

variable (p : PatchChoice) (i N : ℕ)
  (w : Regularity.commonLower (folded X.d f) (folded X.d g) R)
  (z : Accurate p.s (folded X.d f) (folded X.d g) (R/2) (M:ℝ)⁻¹ (X.size N))
  {U : Config (X.size N)}
  (u : U ∈ patch (XuGap.MagneticGrid.reference p.s.ε (X.size N)) ((M:ℝ)⁻¹/X.size N))
  (e : twistedGauge (P.tr.β i N) U ≠ 0)

include w z u e

theorem sector_numerator :
    (2*complementCost p.D p.s)⁻¹^(6*(X.size N)^4-4) ≤ unitMass (Magnetic.overlap U) ∧
    (X.Z i N * P.tr.a N)^2 * (unitMass (Magnetic.overlap U) * (R/2)) ≤
      (nativePair X i N f g U).re := by
  obtain ⟨x,y,j,b⟩ := fixed_floor w p
  obtain ⟨a,v,l,_,q,c⟩ := Accurate.reading p (X.lattice N) z j (by positivity) u e
  refine ⟨a,?_⟩
  have t : nativePair X i N f g U =
      ((X.Z i N * P.tr.a N:ℝ):ℂ)^2 * ((unitMass (Magnetic.overlap U):ℂ) *
        modeRead (folded X.d f) (folded X.d g) v l) := c _
  rw [t,← Complex.ofReal_pow,Complex.re_ofReal_mul,Complex.re_ofReal_mul]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (shrink_loss b q).le (unit_nonnegative _)) (sq_nonneg _)

theorem local_numerator :
    twoFloor p (X.size N) (X.Z i N * P.tr.a N) R ≤ (nativePair X i N f g U).re := by
  obtain ⟨a,v⟩ := sector_numerator p i N w z u e
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right a (half_pos w.1).le)
    (sq_nonneg _)).trans v

end ExactContacts.Marked
