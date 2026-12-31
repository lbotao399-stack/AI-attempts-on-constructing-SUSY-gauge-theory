import MagneticVacuum.Strict
import LatticeDag.Xi

/-! The original P divisor at every cutoff. The pair is never divided by a surrogate. -/

noncomputable section
open Filter Topology MeasureTheory LatticeGap
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1WilsonFrameU01
open XuGap.ActualU1BlockShiftU01 XuGap.ActualU1AdjointAlgebraU01
open XuGap.ActualU2GaugeMass LatticeDag.Periodic
open scoped Matrix Matrix.L2OpNorm
namespace MagneticVacuum

open LatticeGap.Xi LatticeDag.Xi
variable {P : Programme}

theorem original_pos (X : Auxiliary P) (i N : ℕ) :
    0 < (Magnetic.vacuum (X.size N) (P.tr.β i N) 0).re :=
  vacuum_pos (X.lattice N) _

theorem original_ne (X : Auxiliary P) (i N : ℕ) :
    Magnetic.vacuum (X.size N) (P.tr.β i N) 0 ≠ 0 := by
  intro h
  have hpos := original_pos X i N
  rw [h, Complex.zero_re] at hpos
  exact lt_irrefl _ hpos

theorem empty (X : Auxiliary P) (i N : ℕ) : X.corr i N [] = 1 :=
  Magnetic.expect_one _ _ (original_ne X i N)

theorem pair_div (X : Auxiliary P) (i N : ℕ) :
    X.pair i N X.f X.g =
      pairInt X i N / ((Magnetic.vacuum (X.size N) (P.tr.β i N) 0).re : ℂ) := by
  have vi := vacuum_real (n := X.size N) (P.tr.β i N)
  rw [show ((Magnetic.vacuum (X.size N) (P.tr.β i N) 0).re : ℂ) =
    Magnetic.vacuum (X.size N) (P.tr.β i N) 0 from Complex.ext rfl (by simp [vi])]
  rfl

theorem absolute_iff (X : Auxiliary P) (i N : ℕ) (b : ℝ) :
    b * (Magnetic.vacuum (X.size N) (P.tr.β i N) 0).re ≤ ‖pairInt X i N‖ ↔
      b ≤ ‖X.pair i N X.f X.g‖ := by
  have hb := original_pos X i N
  rw [pair_div, norm_div, Complex.norm_real, Real.norm_of_nonneg hb.le, le_div_iff₀ hb]

/-- The fixed sign version keeps every original period and cutoff quantifier. -/
def PairMargin (X : Auxiliary P) : Prop :=
  ∃ b : ℝ, 0 < b ∧ ∀ᶠ i in atTop, ∀ᶠ N in atTop,
    b * (Magnetic.vacuum (X.size N) (P.tr.β i N) 0).re ≤ (pairInt X i N).re

theorem twisted_iff (X : Auxiliary P) : TwistedPair X ↔ PairMargin X := by
  constructor
  · rintro ⟨b, hb, h⟩
    exact ⟨b, hb, h.mono fun _ hi => hi.mono fun _ hn => hn.2⟩
  · rintro ⟨b, hb, h⟩
    exact ⟨b, hb, h.mono fun i hi => hi.mono fun N hn => ⟨original_pos X i N, hn⟩⟩

end MagneticVacuum

#print axioms MagneticVacuum.original_pos
#print axioms MagneticVacuum.original_ne
#print axioms MagneticVacuum.empty
#print axioms MagneticVacuum.pair_div
#print axioms MagneticVacuum.absolute_iff
#print axioms MagneticVacuum.twisted_iff
