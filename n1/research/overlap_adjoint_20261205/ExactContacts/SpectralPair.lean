import ExactContacts.VacuumSize

/-!
# The exact two-mark density from the massless spectrum

The kernel test uses the dimension and chirality on the full
matrix. At distinct marks the coefficient is a complementary
determinant times a principal minor in the positive spin block.
All same-mark entries of the kernel below are set to zero.
-/

noncomputable section
open Filter Topology
open scoped Matrix ComplexConjugate
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure XuGap.OriginalMeasure.Occupied
open LatticeGap LatticeGap.Xi
namespace ExactContacts.Marked

variable {n : ℕ} [NeZero n]

open scoped Classical

def unitMass (D : Op n) := if FourPositive D then complement D else 0

def twoWeight (D : Op n) (p q : Point n) :=
  unitMass D * (minor (zeroProjection D) p q).re

omit [NeZero n] in
theorem unit_nonnegative (D : Op n) : 0 ≤ unitMass D := by
  unfold unitMass
  split
  · exact Real.sqrt_nonneg _
  exact le_rfl

omit [NeZero n] in
theorem two_nonnegative {D : Op n} (r : Reachable D) (p q : Point n) :
    0 ≤ twoWeight D p q := mul_nonneg (unit_nonnegative D) (r.positive p q).1

omit [NeZero n] in
theorem two_same {D : Op n} (r : Reachable D) (p : Point n) : twoWeight D p p = 0 := by
  simp only [twoWeight,r.diagonal,Complex.zero_re,mul_zero]

variable (b : Geometry) {β : ℝ} {U : Config b.n} (h : Magnetic.gaugeDensity β U ≠ 0)
    {p q : Point b.n} (d : p ≠ q)
include h d

theorem complement_formula (k : nullity (Magnetic.overlap U) = 4) :
    gaussian (charge * Magnetic.overlap U) (mark p * mark q) =
      (complement (Magnetic.overlap U) : ℂ) *
        minor (zeroProjection (Magnetic.overlap U)) p q := by
  have r := magnetic_reachable h
  have a := (continuous_mass (Magnetic.overlap U) (mark p * mark q)).tendsto (0:ℝ)
  have z := (Complex.continuous_ofReal.comp
    (magnitude_cont (Magnetic.overlap U + zeroProjection (Magnetic.overlap U)))).tendsto (0:ℝ)
  simp only [deformed_zero,Function.comp_apply] at a z
  have t := (z.mono_left (nhdsWithin_le_nhds (s:=Set.Ioi (0:ℝ)))).mul (r.minor_limit p q)
  refine tendsto_nhds_unique (a.mono_left nhdsWithin_le_nhds) (t.congr' ?_)
  filter_upwards [r,self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (show (0:ℝ)<1 by norm_num))] with m v e f
  dsimp only [Function.comp_apply]
  rw [formula v d,four_mass b h k e (le_of_lt f)]
  ring

theorem spectral_pair :
    gaussian (charge * Magnetic.overlap U) (mark p * mark q) =
      (twoWeight (Magnetic.overlap U) p q : ℂ) := by
  unfold twoWeight unitMass
  split
  next a =>
    rw [complement_formula b h d a.1,Complex.ofReal_mul]
    exact congrArg (_ * ·) (Complex.ext rfl ((magnetic_reachable h).positive p q).2.symm)
  next a =>
    rw [zero_mul,Complex.ofReal_zero]
    exact not_not.mp fun e => a (detected (magnetic_gw h) d ((four_iff (magnetic_gw h) d).mp e))

end ExactContacts.Marked
