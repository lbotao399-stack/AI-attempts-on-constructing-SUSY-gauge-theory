import ExactContacts.ProbeVacuum
import ExactContacts.SampleCap

/-!
# A vacuum increment pays for the marked weight at every rank
-/

noncomputable section
open scoped InnerProductSpace Matrix ComplexConjugate ContDiff
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure XuGap.OriginalMeasure.Occupied
open LatticeGap LatticeGap.Xi XuGap.MagneticGrid XuGap.MagneticFock947
namespace ExactContacts.Marked

variable {n : ℕ} [NeZero n]

open MeasureTheory Filter Topology

variable (b : Geometry) (β : ℝ) {m t : ℝ}

theorem probe_order (x : 0 ≤ t) (y : t ≤ m) (q : m ≤ 1) (A : Config n) :
    probe β t A ≤ probe β m A := by
  by_cases h : twistedGauge β A = 0
  · simp [probe,h]
  rcases y.eq_or_lt with e|e
  · rw [e]
  have a : Magnetic.gaugeDensity β A ≠ 0 := (gauge_eq β A) ▸ h
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
    (compare_mass (show Balanced _ from (magnetic_reachable a).cross)
      (pow_le_pow_left₀ x y 2) (massive_unit a (x.trans_lt e) q))) (gauge_positive _ _)

theorem vacuum_order (x : 0 ≤ t) (y : t ≤ m) (q : m ≤ 1) :
    (Magnetic.vacuum b.n β t).re ≤ (Magnetic.vacuum b.n β m).re := by
  rw [probe_value b β x (y.trans q),probe_value b β (x.trans y) q]
  exact integral_mono (probe_integrable b β x (y.trans q)) (probe_integrable b β (x.trans y) q)
    (probe_order β x y q)

theorem probe_pays (p : 0 ≤ m) (q : m ≤ 1) (A : Config n) :
    probe β 0 A + m^2 * sectorDensity β A ≤ probe β m A := by
  rcases p.eq_or_lt with e|e
  · simp [←e]
  by_cases h : twistedGauge β A = 0
  · simp [probe,sectorDensity,h]
  have a : Magnetic.gaugeDensity β A ≠ 0 := (gauge_eq β A) ▸ h
  rw [probe,deformed_zero,sectorDensity,mul_left_comm (m^2),←mul_add]
  exact mul_le_mul_of_nonneg_left (mass_lower (show Balanced _ from (magnetic_reachable a).cross)
    (massive_unit a e q)) (gauge_positive _ _)

theorem sector_integrable :
    Integrable (sectorDensity β) (linkMeasure b.n) := by
  letI : IsProbabilityMeasure (linkMeasure b.n) := by unfold linkMeasure; infer_instance
  exact (sector_continuous b β).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem vacuum_pays (p : 0 ≤ m) (q : m ≤ 1) :
    m^2 * (∫ A, sectorDensity β A ∂linkMeasure b.n) ≤
      (Magnetic.vacuum b.n β m).re - (Magnetic.vacuum b.n β 0).re := by
  have u := probe_integrable b β le_rfl zero_le_one
  have k := (sector_integrable b β).const_mul (m^2)
  rw [probe_value b β p q,probe_value b β le_rfl zero_le_one,
    le_sub_iff_add_le',← integral_const_mul,← integral_add u k]
  exact integral_mono (u.add k) (probe_integrable b β p q) (probe_pays β p q)

theorem vacuum_spread (p : 0 ≤ m) (q : m ≤ 1) (r : ℝ) :
    m^2 * spread b.n β r ≤
      2 * ((Magnetic.vacuum b.n β m).re - (Magnetic.vacuum b.n β 0).re) := by
  have z : spread b.n β r ≤ 2 * ∫ A, sectorDensity β A ∂linkMeasure b.n := by
    rw [spread,← integral_const_mul]
    exact integral_mono (spread_integrable b β r) ((sector_integrable b β).const_mul _)
      (fun A => spread_sector b β A r)
  linarith only [mul_le_mul_of_nonneg_left z (sq_nonneg m),vacuum_pays b β p q]

end ExactContacts.Marked
