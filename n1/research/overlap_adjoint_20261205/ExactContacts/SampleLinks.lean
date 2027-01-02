import ExactContacts.SampleSector
import ExactContacts.ChiralProfile
import ExactContacts.InvariantDensity

/-!
# The same finite samples recover the magnetic vacuum and all unscaled columns
-/

noncomputable section
namespace ExactContacts.Sampling

open MeasureTheory XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open XuGap.OriginalMeasure.Occupied LatticeGap LatticeGap.Xi XuGap.MagneticGrid
open XuGap.MagneticFock947 ExactContacts.Marked
variable {n m : ℕ} [NeZero n] {β : ℝ} {D : Op n}

theorem integral_sample {Y : Type} [MeasurableSpace Y] {μ : Measure Y}
    {k : ℕ} {F : ℝ → Y → ℝ} (h : ∀ z, Integrable (F z) μ) :
    sample m k (fun z => ∫ y, F z y ∂μ) = ∫ y, sample m k (fun z => F z y) ∂μ := by
  unfold sample
  rw [integral_finset_sum _ (fun j _ => ((h _).div_const _).const_mul _)]
  simp only [integral_const_mul,integral_div]

theorem sample_entry (b : Geometry) (h : slotCount b.n < m) (β : ℝ)
    (p q : Point b.n) (U : Config b.n) :
    sample m 4 (fun z => differenceDensity β z p q U) = linkEntry β p q U := by
  unfold differenceDensity linkEntry
  rw [sample_scale]
  by_cases w : twistedGauge β U = 0
  · rw [w,zero_mul,zero_mul]
  have e : Magnetic.gaugeDensity β U ≠ 0 := (gauge_eq β U) ▸ w
  rw [native_entry b w,chiral_sample (magnetic_gw e) (magnetic_reachable e) h]

theorem sample_column (b : Geometry) (h : slotCount b.n < m) (β : ℝ)
    (w : Point b.n → Point b.n → ℝ) :
    sample m 4 (chiralIntegral β w) = ∫ U, pairedColumn β w U ∂linkMeasure b.n := by
  unfold chiralIntegral
  rw [integral_sample (chiral_integrable β w)]
  refine integral_congr_ae (.of_forall fun U => ?_)
  simp only [chiralColumn,pairedColumn,sample_sum,sample_scale,sample_entry b h]

def emptyIntegral (n : ℕ) [NeZero n] (β z : ℝ) :=
  ∫ U, boostedDensity β z Fin.elim0 U ∂linkMeasure n

theorem sample_vacuum (b : Geometry) (h : slotCount b.n < m) (β : ℝ) :
    sample m 0 (emptyIntegral b.n β) = (Magnetic.vacuum b.n β 0).re := by
  letI : IsProbabilityMeasure (linkMeasure b.n) := by unfold linkMeasure; infer_instance
  have a (z) : Integrable (boostedDensity β z Fin.elim0) (linkMeasure b.n) :=
    (boosted_cont β z _).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  unfold emptyIntegral
  rw [integral_sample a,vacuum_on_links b.even]
  refine integral_congr_ae (.of_forall fun U => ?_)
  dsimp only [boostedDensity]
  rw [sample_scale,vacuum_spectral b]
  by_cases w : twistedGauge β U = 0
  · rw [w,zero_mul,zero_mul]
  have e : Magnetic.gaugeDensity β U ≠ 0 := (gauge_eq β U) ▸ w
  rw [empty_sample (magnetic_gw e) (magnetic_reachable e) h]

end ExactContacts.Sampling
