import ExactContacts.PatchReading
import ExactContacts.NativeVacuum
import ExactContacts.Pair

/-!
# A lower bound for the original magnetic integral and its physical quotient
-/

noncomputable section
open scoped InnerProductSpace Matrix ComplexConjugate ContDiff
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure XuGap.OriginalMeasure.Occupied
open LatticeGap LatticeGap.Xi XuGap.MagneticGrid XuGap.MagneticFock947
namespace ExactContacts.Marked

variable {n : ℕ} [NeZero n]

open MeasureTheory Filter Topology

open scoped ComplexOrder

variable {P : Programme} {X : Xi.Auxiliary P} {f g : GoT.Test} {R : ℝ} {M : ℕ}

def patchMass (X : Xi.Auxiliary P) (p : PatchChoice) (M : ℕ) (R : ℝ) (i N : ℕ) :=
  sectorFloor M (X.size N) (P.tr.β i N) (chartPrice p.s)
    (twoFloor p (X.size N) (X.Z i N * P.tr.a N) R)

def patchRatio (X : Xi.Auxiliary P) (p : PatchChoice) (M : ℕ) (R : ℝ) (i N : ℕ) :=
  patchMass X p M R i N / (Real.exp (P.tr.β i N))^(6*(X.size N)^4)

variable (p : PatchChoice) (i N : ℕ)
  (t : Profiles X.d f g) (w : Regularity.commonLower (folded X.d f) (folded X.d g) R)
  (m : 0 < M)
  (z : Accurate p.s (folded X.d f) (folded X.d g) (R/2) (M:ℝ)⁻¹ (X.size N))

include m in
theorem patch_positive (X : Xi.Auxiliary P) (u : 0 < R) :
    0 < patchMass X p M R i N :=
  sector_pos m (two_floor_pos p _ (mul_pos (X.Z_pos i N) (P.tr.a_pos N)) u)

include t w m z

theorem integral_floor :
    patchMass X p M R i N ≤ (X.Z i N * P.tr.a N)^2 * total X i N f g := by
  have e := gaugeFloor_pos (X.size N) (P.tr.β i N) (chartPrice p.s+4*(M:ℝ)⁻¹*X.size N)
  have a := two_floor_pos p (X.size N) (mul_pos (X.Z_pos i N) (P.tr.a_pos N)) w.1
  rw [total,← integral_const_mul]
  refine (mul_le_mul_of_nonneg_right (ball_volume m (XuGap.MagneticGrid.reference
    p.s.ε (X.size N))) (mul_nonneg e.le a.le)).trans
    (patch_integral _ _ _ _ ((finite X i N f g).const_mul _)
      (fun U => mul_nonneg (scale_pos X i N).le (Complex.nonneg_iff.mp
        (density_nonnegative i N t U)).1) ?_)
  intro U h
  have q := gauge_margin (P.tr.β_nonneg i N) z.margin (expanded_chart (reference_chart p.s _) h)
  have v := e.trans_le q
  have y := congrArg Complex.re (native_density t i N U)
  rw [Complex.re_ofReal_mul,Complex.re_ofReal_mul] at y
  exact (mul_le_mul q (local_numerator p i N w z h v.ne') a.le v.le).trans_eq y

theorem physical_floor (a : 2*X.d ≤ P.tr.side i) :
    0 < patchRatio X p M R i N ∧
    patchRatio X p M R i N ≤ (X.pair i N f g).re ∧ (X.pair i N f g).im = 0 := by
  have u := patch_positive p i N m X w.1
  have e := MagneticVacuum.original_pos X i N
  rw [pair_value N (aligned_pair X a) t,Complex.ofReal_re,Complex.ofReal_im]
  exact ⟨div_pos u (by positivity),
    (div_le_div_of_nonneg_left u.le e
      (vacuum_price (P.tr.β_nonneg i N) (X.lattice N).even)).trans
        (div_le_div_of_nonneg_right (integral_floor p i N t w m z) e.le),rfl⟩

end ExactContacts.Marked
