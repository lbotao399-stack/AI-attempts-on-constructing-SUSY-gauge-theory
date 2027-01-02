import ExactContacts.ChiralTail
import ExactContacts.ChiralProfile

/-!
# Two finite determinant tests with full physical quantifiers
-/

noncomputable section
open scoped InnerProductSpace Matrix ComplexConjugate ContDiff
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure XuGap.OriginalMeasure.Occupied
open LatticeGap LatticeGap.Xi XuGap.MagneticGrid XuGap.MagneticFock947
namespace ExactContacts.Marked

variable {n : ℕ} [NeZero n]

open MeasureTheory Filter Topology

variable {P : Programme} (X : Xi.Auxiliary P)

def normalizedTail (r : ℝ) (i N : ℕ) (z : ℝ) :=
  (X.Z i N * P.tr.a N)^2 * chiralTail (X.size N) (P.tr.β i N) r z /
    (Magnetic.vacuum (X.size N) (P.tr.β i N) 0).re

theorem away_bracket {r : ℝ} (p : 0 < r) (i N : ℕ) :
    Bracket (normalizedTail X r i N) (awayMass X i N r) := by
  rw [away_formula]
  unfold normalizedTail
  simp only [div_eq_inv_mul]
  exact ((tail_bracket (X.lattice N) _ p).smul (scale_pos X _ _).le).smul
    (inv_nonneg.mpr (MagneticVacuum.original_pos X i N).le)

def SourceMargin : Prop :=
  ∃ r : ℝ, 0 < r ∧ ∃ b : ℝ, 0 < b ∧ MagneticVacuum.Rectangles fun i N =>
    ∃ z : ℝ, 0 < z ∧ z ≤ 1 ∧ z^4*b < 32 * normalizedTail X r i N (z/2) - normalizedTail X r i N z

def SourceBound : Prop :=
  ∀ r : ℝ, 0 < r → ∃ C : ℝ, ∀ᶠ i in atTop, ∀ᶠ N in atTop,
    ∃ z : ℝ, 0 < z ∧ z ≤ 1 ∧ normalizedTail X r i N z < z^4*C

theorem signal_iff_source : MagneticVacuum.Signal X ↔ SourceMargin X := by
  rw [signal_iff_tail]
  constructor
  · rintro ⟨r,p,b,q,m,h,t⟩
    refine ⟨r,p,b/2,half_pos q,m,h,fun j k => ?_⟩
    obtain ⟨N,y,v⟩ := t j k
    exact ⟨N,y,fun l a => (away_bracket X p _ _).test_lower.mp
      ((half_lt_self q).trans_le ((away_lower_iff X _ _ _ _).mpr (v l a)))⟩
  rintro ⟨r,p,b,q,m,h,t⟩
  refine ⟨r,p,b,q,m,h,fun j k => ?_⟩
  obtain ⟨N,y,v⟩ := t j k
  exact ⟨N,y,fun l a => (away_lower_iff X _ _ _ _).mp
    ((away_bracket X p _ _).test_lower.mpr (v l a)).le⟩

theorem pairs_iff_source :
    (∀ f g : GoT.Test, SepP X.d [f,g] →
      ∃ C : ℝ, ∀ᶠ i in atTop, ∀ᶠ N in atTop, ‖X.pair i N f g‖ ≤ C) ↔ SourceBound X := by
  rw [pairs_iff_tail]
  constructor
  · intro h r p
    obtain ⟨C,w⟩ := h r p
    refine ⟨C+1,w.mono fun i v => v.mono fun N u => (away_bracket X p _ _).test_upper.mp ?_⟩
    rw [away_formula]
    exact ((div_le_iff₀ (MagneticVacuum.original_pos X i N)).mpr u).trans_lt
      (lt_add_one _)
  intro h r p
  obtain ⟨C,w⟩ := h r p
  refine ⟨C,w.mono fun i v => v.mono fun N u => ?_⟩
  have t := (away_bracket X p i N).test_upper.mpr u
  rw [away_formula,div_lt_iff₀ (MagneticVacuum.original_pos X i N)] at t
  exact t.le

end ExactContacts.Marked
