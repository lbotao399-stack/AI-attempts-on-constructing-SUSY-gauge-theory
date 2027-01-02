import ExactContacts.WilsonRelative

/-!
# The normalized complex response of the original pair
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

variable {z : ℂ} {ε : ℝ}

theorem pair_quotient (v : Marked.Profiles X.d f g) (d : 2*X.d ≤ Q.tr.side i)
    (h : 0 < Marked.total X i N f g) (z : ℂ) :
    magneticPair X i N f g (Q.tr.β i N+z) / X.pair i N f g =
     ((marked X i N f g v).wilson (Q.tr.β i N) z / ↑((marked X i N f g v).Z (Q.tr.β i N))) /
     ((vacuumLaw (X.lattice N) true).wilson (Q.tr.β i N) z /
       ↑((vacuumLaw (X.lattice N) true).Z (Q.tr.β i N))) := by
  rw [wilson_pair v h,realPair_eq v h d,RealPair,Complex.ofReal_div,Complex.ofReal_mul,
    div_div_div_comm,mul_div_mul_left _ _ (Complex.ofReal_ne_zero.mpr (Marked.scale_pos X i N).ne')]

theorem physical_ratio (v : Marked.Profiles X.d f g) (d : 2*X.d ≤ Q.tr.side i)
    (a : 0 < Q.tr.β i N) (h : 0 < Marked.total X i N f g) (p : 0 < C)
    (j : (marked X i N f g v).warmCost (Q.tr.β i N) C)
    (e : (vacuumLaw (X.lattice N) true).warmCost (Q.tr.β i N) C)
    (k : ‖z‖ ≤ Q.tr.β i N/2) (u : 0 ≤ ε) (w : ε ≤ 1/2)
    (r : 2*Real.log C*(‖z‖ * (X.size N:ℝ)^4) ≤ Q.tr.β i N*Real.log (1+ε)) :
    magneticNumerator X N f g (Q.tr.β i N+z) ≠ 0 ∧
    partition true (X.size N) (Q.tr.β i N+z) ≠ 0 ∧
    ‖magneticPair X i N f g (Q.tr.β i N+z) / X.pair i N f g - 1‖ ≤ 4*ε := by
  obtain ⟨b,c,y⟩ := complex_ratio _ _ a k p j e u w r
  rw [←wilson_numerator v h] at b
  rw [←wilson_vacuum] at c
  rw [pair_quotient v d h]
  exact ⟨right_ne_zero_of_mul b,right_ne_zero_of_mul c,y⟩

end TiltLaw

end ExactContacts.Curvature
