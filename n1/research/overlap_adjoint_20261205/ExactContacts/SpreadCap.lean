import ExactContacts.TraceMargin

/-!
# Uniform sector domination including coincident sites
-/

noncomputable section
open scoped InnerProductSpace Matrix ComplexConjugate ContDiff
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure XuGap.OriginalMeasure.Occupied
open LatticeGap LatticeGap.Xi XuGap.MagneticGrid XuGap.MagneticFock947
namespace ExactContacts.Marked

variable {n : ℕ} [NeZero n]

open MeasureTheory Filter Topology

variable (b : Geometry) (β : ℝ) (A : Config b.n)

theorem sector_nonneg : 0 ≤ sectorDensity β A :=
  mul_nonneg (gauge_positive _ _) (unit_nonnegative _)

theorem sector_cap (p : 0 ≤ β) : sectorDensity β A ≤ Real.exp β^(6*b.n^4) := by
  by_cases z : twistedGauge β A = 0
  · rw [sectorDensity,z,zero_mul]
    positivity
  have h := bounded_mass (magnetic_reachable ((gauge_eq β A) ▸ z))
  exact (mul_le_mul_of_nonneg_left h (gauge_positive β A)).trans
    ((mul_one _).le.trans (gauge_ceiling β p A))

theorem trace_nonneg (x : Site b.n) : 0 ≤ traceDensity β x A := by
  by_cases h : twistedGauge β A = 0
  · rw [traceDensity,h,zero_mul]
  rw [traceDensity,← site_trace b h]
  exact mul_nonneg (gauge_positive β A) (end_nonneg (XuGap.MagneticGrid.site_nonnegative A) _)

theorem spread_anti {r s : ℝ} (p : r ≤ s) :
    spreadDensity β s A ≤ spreadDensity β r A := by
  unfold spreadDensity
  refine Finset.le_inf' _ _ fun x h => le_trans (Finset.inf'_le _ h) ?_
  unfold traceOutside
  refine Finset.sum_le_sum fun y _ => ?_
  by_cases a : s < radius x y
  · rw [if_pos a,if_pos (p.trans_lt a)]
  rw [if_neg a]
  split
  · exact trace_nonneg b β A _
  exact le_rfl

theorem spread_sector (r : ℝ) :
    spreadDensity β r A ≤ 2 * sectorDensity β A := by
  rw [← sector_density b]
  obtain ⟨x,h⟩ := (Finset.univ_nonempty : (Finset.univ : Finset (Site b.n)).Nonempty)
  unfold spreadDensity
  refine le_trans (Finset.inf'_le _ h) ?_
  unfold traceOutside
  refine Finset.sum_le_sum fun y _ => ?_
  split
  · exact le_rfl
  exact trace_nonneg b β A y

theorem spread_cap (p : 0 ≤ β) (r : ℝ) :
    ‖spreadDensity β r A‖ ≤ 2^(b.n^4) * Real.exp β^(6*b.n^4) := by
  rw [Real.norm_of_nonneg (spread_nonneg b _ _ _)]
  refine (spread_sector b β A r).trans (mul_le_mul ?_ (sector_cap b β A p)
    (sector_nonneg b β A) (by positivity))
  simpa only [pow_one] using (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
    (Nat.one_le_pow _ _ (NeZero.pos b.n) : 1 ≤ b.n^4))

theorem spread_mono {r s : ℝ} (p : r ≤ s) :
    spread b.n β s ≤ spread b.n β r :=
  integral_mono (spread_integrable b _ _) (spread_integrable b _ _) (fun U => spread_anti b β U p)

end ExactContacts.Marked
