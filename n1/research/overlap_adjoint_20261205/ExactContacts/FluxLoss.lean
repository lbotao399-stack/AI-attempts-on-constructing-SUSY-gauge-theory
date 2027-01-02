import ExactContacts.LocalDisk
import ExactContacts.Outside

/-!
# Control of the saturated magnetic sector on the discarded set at every separation
-/

noncomputable section
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
open MeasureTheory Filter Topology
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualMicroscopicRowsU01
open XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualU1GaugeContinuityU01
open LatticeGap
namespace ExactContacts.Fluctuation

variable {n : ℕ} [NeZero n] {d k J : ℕ} {a β R : ℝ}

open Curvature LatticeGap.Xi Marked MagneticVacuum
open XuGap.MagneticGrid
variable {P : Programme} {m : ℕ} {L : ℝ}

theorem thin_comparison (v : vacuum_product d m (1/2) 2 L)
    (h : pair_product d m (1/2) 2 L) (X : Auxiliary P) :
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ i in atTop, ∀ᶠ N in atTop, ∀ y : ℝ, 0 < y →
      ∀ (x : Site (X.size N)) (F : Site (X.size N) → Config (X.size N) → ℂ),
        localFamily d m (P.tr.β i N) y x F →
        let S := thin true F y L
        (∫ U in S, weight true (P.tr.β i N) U ∂linkMeasure (X.size N)) ≤
          1/2 * mass true (X.size N) (P.tr.β i N) ∧
        ∀ R : ℝ, (∫ U in S, spreadDensity (P.tr.β i N) R U ∂linkMeasure (X.size N)) ≤
          1/2 * spread (X.size N) (P.tr.β i N) r := by
  have a : X.f ≠ 0 := fun z => X.f_int (by simp [z])
  have b : X.g ≠ 0 := fun z => X.g_int (by simp [z])
  obtain ⟨r,l,C,c,w⟩ := fixed_spread (original_profiles X)
  obtain ⟨M,t⟩ := v
  have e := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num)).comp (Radial.volume_tends X)
  refine ⟨r,l,?_⟩
  filter_upwards [P.tr.side_lim.eventually_ge_atTop (2*X.d)] with i s
  filter_upwards [running_ceiling X i,(running P.tr i).eventually_ge_atTop 1,
    (size_tends X).eventually_ge_atTop M,h (original_profiles X) a b,
    (e.mul_const C).eventually_le_const (by simp : (0:ℝ)*C < 1/2)] with N k g j u f
  intro z y x F q S
  have d₀ : (2:ℝ) ≤ 2^((X.size N)^4) :=
    le_self_pow₀ (by norm_num) (pow_ne_zero 4 (NeZero.ne (X.size N)))
  constructor
  · apply le_trans (t (X.lattice N) j _ g k true z y x F q true _
      (weight_int (X.lattice N) _ _) ?_)
    · exact mul_le_mul_of_nonneg_right
        (pow_le_of_le_one (by norm_num) (by norm_num) (pow_ne_zero 4 (NeZero.ne (X.size N))))
        (positive (X.lattice N) _ (zero_le_one.trans g)).le
    exact fun U => (weight_bare (X.lattice N).even true _ U).trans
      (le_mul_of_one_le_left (bare_nonneg _ _ _) (by linarith))
  intro R
  refine (u i s g k z y x F q true _ (spread_integrable (X.lattice N) _ _) ?_).trans ?_
  · intro U
    exact (spread_sector (X.lattice N) _ _ _).trans
      ((mul_le_mul_of_nonneg_left (sector_bare _ _) (by norm_num)).trans
        (mul_le_mul_of_nonneg_right d₀ (bare_nonneg _ _ _)))
  have p : 0 ≤ spread (X.size N) (P.tr.β i N) r :=
    integral_nonneg (spread_nonneg (X.lattice N) _ _)
  exact (mul_le_mul_of_nonneg_left (w i s N) (by positivity)).trans
    (by rw [←mul_assoc];exact mul_le_mul_of_nonneg_right f p)

end ExactContacts.Fluctuation
