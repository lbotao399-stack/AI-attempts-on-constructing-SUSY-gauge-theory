import ExactContacts.KernelCap
import ExactContacts.SpectralPair

/-!
# The exact weight and the marginal on all site-colour pairs

A site can contribute two different colours. The equal-point
ordered projection weight is zero. This statement does not use
a same-point product of two ordinarily centred fields.
-/

noncomputable section
open Filter Topology
open scoped Matrix ComplexConjugate
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure XuGap.OriginalMeasure.Occupied
open LatticeGap LatticeGap.Xi
namespace ExactContacts.Marked

variable {n : ℕ} [NeZero n]

omit [NeZero n] in
section
variable {D : Op n} (r : Reachable D)
include r

theorem bounded_mass : unitMass D ≤ 1 := by
  have w : Balanced D := r.cross
  unfold unitMass
  split
  · exact Real.sqrt_le_one.mpr w.lift.bound
  exact zero_le_one

theorem bounded_vacuum : magnitude D ≤ 1 := by
  have w : Balanced D := r.cross
  exact Real.sqrt_le_one.mpr w.bound

theorem any_pair_iff {p q : Point n} (a : FourPositive D) :
    twoWeight D p q = 0 ↔ (minor (zeroProjection D) p q).re = 0 := by
  rw [twoWeight,unitMass,if_pos a,mul_eq_zero,or_iff_right (positive_complement r).ne']

theorem marginal_mass (p : Point n) :
    (∑ q : Point n, twoWeight D p q) =
      unitMass D * (zeroProjection D (first p) (first p)).re := by
  by_cases a : FourPositive D
  · simp only [twoWeight,← Finset.mul_sum,← Complex.re_sum,marginal r a]
  simp [twoWeight,unitMass,a]

theorem sum_two :
    (∑ p : Point n, ∑ q : Point n, twoWeight D p q) = 2 * unitMass D := by
  by_cases a : FourPositive D
  · simp only [marginal_mass r,← Finset.mul_sum,← Complex.re_sum,trace_two r a]
    simp [mul_comm]
  simp [twoWeight,unitMass,a]

theorem positive_mass_iff : 0 < unitMass D ↔ FourPositive D := by
  unfold unitMass
  split
  · simp_all only [positive_complement r]
  next a => simp [a]

theorem pair_detects : (∃ p q : Point n, p ≠ q ∧ 0 < twoWeight D p q) ↔ FourPositive D := by
  rw [← positive_mass_iff r]
  constructor
  · rintro ⟨p,q,_,h⟩
    exact lt_of_le_of_ne (unit_nonnegative D) fun z => by simp [twoWeight,← z] at h
  intro a
  by_contra h
  have zero (p q : Point n) : twoWeight D p q = 0 := by
    by_cases e : p = q
    · rw [e,two_same r]
    exact le_antisymm (not_lt.mp fun y => h ⟨p,q,e,y⟩) (two_nonnegative r p q)
  have g := sum_two r
  simp only [zero,Finset.sum_const_zero] at g
  exact (by positivity : 0 < 2 * unitMass D).ne g

end

end ExactContacts.Marked
