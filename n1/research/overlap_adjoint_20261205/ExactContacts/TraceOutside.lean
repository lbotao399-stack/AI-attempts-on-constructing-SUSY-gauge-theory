import ExactContacts.TraceDensity

/-!
# The least occupied trace outside one physical ball

The center may depend on the link field. There is no choice of
a measurable basis of zero modes. The integrand is continuous
including across changes in the number of zero modes.
-/

noncomputable section
open scoped InnerProductSpace Matrix ComplexConjugate ContDiff
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure XuGap.OriginalMeasure.Occupied
open LatticeGap LatticeGap.Xi XuGap.MagneticGrid XuGap.MagneticFock947
namespace ExactContacts.Marked

variable {n : ℕ} [NeZero n]

open MeasureTheory Finset

def traceOutside (β r : ℝ) (x : Site n) (U : Config n) :=
  ∑ y : Site n, if r < radius x y then traceDensity β y U else 0

def spreadDensity (β r : ℝ) (U : Config n) :=
  univ.inf' univ_nonempty (fun x : Site n => traceOutside β r x U)

def spread (n : ℕ) [NeZero n] (β r : ℝ) :=
  ∫ U, spreadDensity β r U ∂linkMeasure n

variable (b : Geometry) (β r : ℝ)

theorem spread_continuous : Continuous (spreadDensity (n:=b.n) β r) := by
  refine Continuous.finset_inf'_apply (f:=traceOutside β r) univ_nonempty fun x _ => ?_
  unfold traceOutside
  refine continuous_finset_sum _ fun y _ => ?_
  by_cases h : r < radius x y
  · simpa only [if_pos h] using (trace_continuous b β y :
      Continuous (fun U => traceDensity β y U))
  simpa only [if_neg h] using (continuous_const : Continuous fun _ : Config b.n => (0:ℝ))

theorem spread_integrable : Integrable (spreadDensity β r) (linkMeasure b.n) := by
  letI : IsProbabilityMeasure (linkMeasure b.n) := by unfold linkMeasure; infer_instance
  exact (spread_continuous b β r).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem outside_formula (x : Site b.n) (U : Config b.n) :
    traceOutside β r x U = twistedGauge β U *
      outsideEnd (XuGap.MagneticGrid.siteWeight U) radius r x := by
  by_cases h : twistedGauge β U = 0
  · simp [traceOutside,traceDensity,h]
  simp only [traceOutside,outsideEnd,farEnd,radius_dist,traceDensity,site_trace b h,mul_sum]
  exact sum_congr rfl fun y _ => by split <;> simp

theorem spread_formula (U : Config b.n) :
    spreadDensity β r U = twistedGauge β U *
      leastOutside (XuGap.MagneticGrid.siteWeight U) radius r := by
  have p := gauge_positive β U
  let f := outsideEnd (XuGap.MagneticGrid.siteWeight U) radius r
  change univ.inf' univ_nonempty (fun x => traceOutside β r x U) =
    twistedGauge β U * univ.inf' univ_nonempty f
  apply le_antisymm
  · obtain ⟨x,h,a⟩ := exists_mem_eq_inf' univ_nonempty f
    rw [a]
    exact (inf'_le _ h).trans_eq (outside_formula b β r x U)
  refine le_inf' _ _ fun x h => ?_
  rw [outside_formula]
  exact mul_le_mul_of_nonneg_left (inf'_le f h) p

end ExactContacts.Marked
