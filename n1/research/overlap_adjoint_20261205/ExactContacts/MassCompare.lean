import ExactContacts.RelativePair

/-!
# Comparison on the full cone of separated nonnegative tests
-/

noncomputable section
open scoped InnerProductSpace Matrix ComplexConjugate ContDiff
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure XuGap.OriginalMeasure.Occupied
open LatticeGap LatticeGap.Xi XuGap.MagneticGrid XuGap.MagneticFock947
namespace ExactContacts.Marked

variable {n : ℕ} [NeZero n]

open MeasureTheory Filter Topology

variable {P : Programme} {X : Xi.Auxiliary P} {f g : GoT.Test} (t : Profiles X.d f g)

include t in
theorem null_profile {i : ℕ} (a : 2*X.d ≤ P.tr.side i) (N : ℕ) {m : ℝ} (p : 0 ≤ m)
    (r : m ≤ 1) (z : f = 0 ∨ g = 0) : massivePair X i N f g m = 0 := by
  have e : profileMask X N f g = 0 := by
    funext x y
    change cell X.d f (unitSite x.1) * cell X.d g (unitSite y.1) = 0
    rcases z with h|h <;> simp [h,cell]
  rw [massive_ratio t a N p r,e]
  simp [massiveIntegral,massiveColumn]

include t in
theorem mass_compare :
    ∀ᶠ i in atTop, ∀ᶠ N in atTop, ∀ m : ℝ, 0 ≤ m → m ≤ smallMass (X.size N) →
      ‖X.pair i N f g‖ ≤ 2 * (massivePair X i N f g m).re ∧
      (massivePair X i N f g m).re ≤ 2 * ‖X.pair i N f g‖ := by
  filter_upwards [P.tr.side_lim.eventually_ge_atTop (2*X.d)] with i a
  by_cases z : f = 0 ∨ g = 0
  · refine .of_forall fun N m h e => ?_
    have y : X.pair i N f g = 0 := null_profile t a N le_rfl zero_le_one z
    simp [y,null_profile t a N h (e.trans (mass_interval _).2) z]
  push_neg at z
  filter_upwards [running_ceiling X i,relative_pair t z.1 z.2
    (by norm_num : (0:ℝ) < 1/4)] with N c j
  intro m h e
  have d := (Complex.abs_re_le_norm _).trans (j i a c m h e)
  rw [Complex.sub_re,←norm_re (pair_nonnegative N (aligned_pair X a) t),abs_le] at d
  have p := pow_le_of_le_one (by norm_num : (0:ℝ) ≤ 1/4) (by norm_num)
    (pow_ne_zero 4 (NeZero.ne (X.size N)))
  have q := mul_le_mul_of_nonneg_right p (norm_nonneg (X.pair i N f g))
  have k := norm_nonneg (X.pair i N f g)
  constructor <;> linarith

end ExactContacts.Marked
