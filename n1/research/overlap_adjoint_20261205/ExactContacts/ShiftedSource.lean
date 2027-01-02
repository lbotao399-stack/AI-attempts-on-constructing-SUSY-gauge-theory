import ExactContacts.WilsonMove

/-!
# A change of coupling inside the original saturated Berezin integral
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

def magneticNumerator (X : Auxiliary Q) (N : ℕ) (f g : GoT.Test) (z : ℂ) :=
  ∫ U, complexGauge true z U * source X N f g U ∂linkMeasure (X.size N)

def magneticPair (X : Auxiliary Q) (i N : ℕ) (f g : GoT.Test) (z : ℂ) :=
  (((X.Z i N * Q.tr.a N)^2:ℝ):ℂ) * magneticNumerator X N f g z /
    partition true (X.size N) z

theorem wilson_numerator (v : Marked.Profiles X.d f g) (h : 0 < Marked.total X i N f g)
    (β : ℝ) (z : ℂ) :
    Complex.exp (-z*(6*(X.size N:ℂ)^4)) * magneticNumerator X N f g (β+z) =
    (marked X i N f g v).wilson β z := by
  rw [magneticNumerator,←integral_const_mul,wilson]
  refine integral_congr_ae (.of_forall fun U => ?_)
  dsimp only
  rw [complex_shift,marked_undivided v h,mul_assoc (Complex.exp _),
    ←mul_assoc (Complex.exp _),←Complex.exp_add,deficit]
  push_cast
  rw [show -z*(6*(X.size N:ℂ)^4)+z*↑(Recon.Partition.action (face true U)) =
    -z*(6*(X.size N:ℂ)^4-↑(Recon.Partition.action (face true U))) by ring]
  rfl

theorem wilson_vacuum (b : Geometry) (P : Bool) (β : ℝ) (z : ℂ) :
    Complex.exp (-z*(6*(b.n:ℂ)^4)) * partition P b.n (β+z) = (vacuumLaw b P).wilson β z :=
  centered b P _ _

theorem wilson_pair (v : Marked.Profiles X.d f g) (h : 0 < Marked.total X i N f g)
    (β : ℝ) (z : ℂ) :
    magneticPair X i N f g (β+z) =
      (((X.Z i N * Q.tr.a N)^2:ℝ):ℂ) * (marked X i N f g v).wilson β z /
        (vacuumLaw (X.lattice N) true).wilson β z := by
  rw [magneticPair,←wilson_numerator v h,←wilson_vacuum,mul_left_comm]
  exact (mul_div_mul_left _ _ (Complex.exp_ne_zero _)).symm

end TiltLaw

end ExactContacts.Curvature
