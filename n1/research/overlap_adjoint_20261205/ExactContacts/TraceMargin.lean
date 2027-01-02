import ExactContacts.TraceCompare
import ExactContacts.Pair

/-!
# The signal and all separated upper bounds in one spectral variable
-/

noncomputable section
open scoped InnerProductSpace Matrix ComplexConjugate ContDiff
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure XuGap.OriginalMeasure.Occupied
open LatticeGap LatticeGap.Xi XuGap.MagneticGrid XuGap.MagneticFock947
namespace ExactContacts.Marked

variable {n : ℕ} [NeZero n]

open MeasureTheory Filter Topology

open MagneticVacuum

variable {P : Programme} (X : Auxiliary P)

def SpreadMargin : Prop :=
  ∃ r : ℝ, 0 < r ∧ ∃ b : ℝ, 0 < b ∧ Rectangles fun i N =>
    b * (Magnetic.vacuum (X.size N) (P.tr.β i N) 0).re ≤
      (X.Z i N * P.tr.a N)^2 * spread (X.size N) (P.tr.β i N) r

def SpreadBound : Prop :=
  ∀ r : ℝ, 0 < r → ∃ C : ℝ, ∀ᶠ i in atTop, ∀ᶠ N in atTop,
    (X.Z i N * P.tr.a N)^2 * spread (X.size N) (P.tr.β i N) r ≤
      C * (Magnetic.vacuum (X.size N) (P.tr.β i N) 0).re

theorem tail_iff_spread : TailMargin X ↔ SpreadMargin X := by
  constructor
  · rintro ⟨r,p,b,u,m,h,t⟩
    refine ⟨r/4,by positivity,b/2,by positivity,m,h,fun k n => ?_⟩
    obtain ⟨N,a,z⟩ := t k n
    refine ⟨N,a,fun j l => ?_⟩
    have v := (z j l).trans (mul_le_mul_of_nonneg_left (tail_le (X.lattice N) _ p)
      (sq_nonneg _))
    linarith only [v]
  rintro ⟨r,p,b,u,m,h,t⟩
  refine ⟨r/2,by positivity,2*b/5,by positivity,m,h,fun k n => ?_⟩
  obtain ⟨N,a,z⟩ := t k n
  refine ⟨N,a,fun j l => ?_⟩
  have v := mul_le_mul_of_nonneg_left
    (spread_le (X.lattice N) (P.tr.β (m j) N) (half_pos p))
    (sq_nonneg (X.Z (m j) N * P.tr.a N))
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at v
  linarith only [v,z j l]

theorem bound_iff_spread : TailBound X ↔ SpreadBound X := by
  constructor
  · intro h r p
    obtain ⟨C,w⟩ := h _ (half_pos p)
    refine ⟨5*C/2,w.mono fun i z => z.mono fun N a => ?_⟩
    have v := mul_le_mul_of_nonneg_left
      (spread_le (X.lattice N) (P.tr.β i N) (half_pos p))
      (sq_nonneg (X.Z i N * P.tr.a N))
    rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at v
    linarith only [v,a]
  intro h r p
  obtain ⟨C,w⟩ := h (r/4) (by positivity)
  refine ⟨2*C,w.mono fun i z => z.mono fun N a => ?_⟩
  have v := mul_le_mul_of_nonneg_left (tail_le (X.lattice N) (P.tr.β i N) p)
    (sq_nonneg (X.Z i N * P.tr.a N))
  linarith only [v,a]

theorem signal_iff_spread : Signal X ↔ SpreadMargin X :=
  (signal_iff_tail X).trans (tail_iff_spread X)

theorem pairs_iff_spread :
    (∀ f g : GoT.Test, SepP X.d [f,g] →
      ∃ C : ℝ, ∀ᶠ i in atTop, ∀ᶠ N in atTop, ‖X.pair i N f g‖ ≤ C) ↔ SpreadBound X :=
  (pairs_iff_tail X).trans (bound_iff_spread X)

end ExactContacts.Marked
