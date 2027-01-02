import ExactContacts.PairRatio
import ExactContacts.RunningShell

/-! # A common lower scale for all sufficiently small spread radii -/

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open MeasureTheory Filter Topology
open LatticeGap LatticeGap.Xi LatticeMove LatticeDag.Exchange
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualMicroscopicRowsU01
open XuGap.NativePTransitions947 XuGap.NativePTransitionCocycle947
open XuGap.NativePSU2947 XuGap.MagneticGrid
open XuGap.OriginalMeasure XuGap.OriginalMeasure.Occupied
open ExactContacts.Marked ExactContacts.Curvature
namespace ExactContacts.FluxShift

variable {n : ℕ} [NeZero n]

theorem spread_floor :
    ∃ c : ℝ, 0 < c ∧ ∀ {Q : Programme} (X : Auxiliary Q),
      ∃ r : ℝ, 0 < r ∧ ∀ᶠ N in atTop, ∀ i, 2*X.d ≤ Q.tr.side i →
      Q.tr.β i N ≤ (X.size N:ℝ)^2 → ∀ R, R ≤ r →
      Curvature.scale (X.size N) (Q.tr.β i N) * c^((X.size N)^4) ≤
        spread (X.size N) (Q.tr.β i N) R := by
  obtain ⟨c,p,u⟩ := Radial.pair_floor
  refine ⟨c/2,half_pos p,?_⟩
  intro Q X
  have a : X.f ≠ 0 := fun z => X.f_int (by simp [z])
  have b : X.g ≠ 0 := fun z => X.g_int (by simp [z])
  obtain ⟨r,e,C,h,v⟩ := fixed_spread (original_profiles X)
  refine ⟨r,e,?_⟩
  filter_upwards [u (original_profiles X) a b, ((tendsto_pow_atTop_atTop_of_one_lt
    (by norm_num : (1:ℝ) < 2)).comp (Radial.volume_tends X)).eventually
      (eventually_ge_atTop C)] with N y k
  intro i s j R l
  have q := Q.tr.β_nonneg i N
  have t : Curvature.scale (X.size N) (Q.tr.β i N) * c^((X.size N)^4) ≤
      C * spread (X.size N) (Q.tr.β i N) r := by
    rw [Curvature.scale,mul_right_comm]
    exact (y i s j).trans (v i s N)
  rw [div_pow,←mul_div_assoc,div_le_iff₀' (by positivity)]
  refine t.trans (mul_le_mul k (spread_mono (X.lattice N) _ l) ?_ (by positivity))
  exact integral_nonneg (spread_nonneg (X.lattice N) _ _)

end ExactContacts.FluxShift
