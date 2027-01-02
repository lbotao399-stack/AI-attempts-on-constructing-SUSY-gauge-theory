import ExactContacts.MarkedWarm

/-!
# Exact magnetic weight and scalar after varying the bare coupling
-/

noncomputable section
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
open MeasureTheory Filter Topology
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open LatticeGap LatticeGap.Xi ExactContacts.Marked ExactContacts.Radial
namespace ExactContacts.Curvature

variable {n : ℕ} [NeZero n] {β t c C : ℝ}

attribute [local instance] linkProb
namespace TiltLaw

variable {P : Bool} (l : TiltLaw n P) {x y h : ℝ}

open scoped ComplexOrder
variable {Q : Programme} {X : Auxiliary Q} {f g : GoT.Test} {i N : ℕ}

open XuGap.OriginalMeasure.Occupied

def source (X : Auxiliary Q) (N : ℕ) (f g : GoT.Test) (U : Config (X.size N)) :=
  gaussian (charge * Magnetic.overlap U) (weighted X N f * weighted X N g)

theorem marked_undivided (v : Marked.Profiles X.d f g) (h : 0 < Marked.total X i N f g)
    (y : ℝ) (U : Config (X.size N)) :
    ((marked X i N f g v).W y U:ℂ) =
      (Magnetic.gaugeDensity y U : ℂ) * source X N f g U := by
  let t := Q.tr.β i N-y
  have a := (marked X i N f g v).tilt (Q.tr.β i N) t U
  have b := bare_shift true (Q.tr.β i N) t U
  rw [marked_at v h,show Q.tr.β i N-t=y by unfold t;ring] at a
  rw [show Q.tr.β i N-t=y by unfold t;ring] at b
  have p : (row X i N f g U:ℂ) = (bare true (Q.tr.β i N) U:ℂ) * source X N f g U :=
    Complex.ext rfl (Complex.nonneg_iff.mp (density_nonnegative i N v U)).2
  change _ = (bare true y U:ℂ) * _
  apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (pow_ne_zero (6*(X.size N)^4) (Real.exp_pos t).ne'))
  rw [←Complex.ofReal_mul,←a,Complex.ofReal_mul,p,←mul_assoc,←Complex.ofReal_mul,b,Complex.ofReal_mul,
    mul_assoc]

theorem physical_scalar (v : Marked.Profiles X.d f g) (h : 0 < Marked.total X i N f g)
    (d : 2*X.d ≤ Q.tr.side i) :
    (X.pair i N f g).re = (X.Z i N * Q.tr.a N)^2 * (marked X i N f g v).Z (Q.tr.β i N) /
      (vacuumLaw (X.lattice N) true).Z (Q.tr.β i N) := by
  rw [marked_total v h,vacuum_Z,pair_value N (aligned_pair X d) v,Complex.ofReal_re]
  rfl

end TiltLaw

end ExactContacts.Curvature
