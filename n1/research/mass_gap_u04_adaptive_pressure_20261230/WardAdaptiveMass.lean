import XuGap.WardAdaptivePressure
import XuGap.WardResolventSea
import XuGap.WardResolventCeiling

/-!
# Ordinary positive densities at two equally spaced squared masses
-/

noncomputable section
open MeasureTheory
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open XuGap.ActualU1SourceWellDefinedU01

open scoped Matrix BigOperators
open XuGap.WardGram
namespace XuGap.WardAdaptive

variable {n : ℕ} [NeZero n] (β m : ℝ)

def nextMass (v : ℝ) := testMass m (WardResolvent.probe v)

def seaEntry (v : ℝ) := Measured.Sea.density (n := n) β (nextMass m v)

variable {v : ℝ}

theorem nextMass_pos (hv : 0 < v) (hs : v < 1) : 0 < nextMass m v :=
  testMass_pos m (WardResolvent.probe_pos hv hs)

theorem nextMass_sq (hv : 0 < v) (hs : v < 1) :
    nextMass m v ^ 2 = m^2 + v * (1-m^2) := by
  rw [nextMass,WardResolvent.exact_mass,WardResolvent.exact_mix hv hs]

theorem seaEntry_eq (e : Even n) (U : Config n) :
    seaEntry β m v U = gaugeDensity β U * liftMass (kernel U m) v := by
  rw [liftMass,WardResolvent.ordinary, Fintype.card_fin, ← mul_div_assoc, ← density,
    WardResolvent.shift_density β U m _ e, mul_div_cancel_left₀ _
      (WardResolvent.factor_pos _ _).ne']
  rfl

theorem seaEntry_nn (e : Even n) (U : Config n) : 0 ≤ seaEntry β m v U := by
  rw [seaEntry_eq β m e]
  exact mul_nonneg (density_nonneg _ _)
    (div_nonneg (pressure_nonneg _ _ _) (WardResolvent.factor_pos _ _).le)

theorem seaEntry_cont (e : Even n) : Continuous (seaEntry (n := n) β m v) :=
  Measured.Sea.density_continuous β _ e

theorem seaEntry_int (e : Even n) :
    Integrable (seaEntry (n := n) β m v) (linkMeasure n) := by
  letI := links_probability n
  exact (seaEntry_cont β m e).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem compare_mass (e : Even n) (hm : 0 ≤ m) (hu : m ≤ 1) (hv : 0 < v)
    (hs : 2*v < 1) (U : Config n) :
    seaEntry β m v U ≤ seaEntry β m (2*v) U ∧
    seaEntry β m (2*v) U ≤ 2^slotCount n * seaEntry β m v U := by
  rw [seaEntry_eq β m e,seaEntry_eq β m e]
  by_cases he : gaugeDensity β U = 0
  · simp [he]
  have h := mass_order (kernel U m) hv hs (WardResolvent.physical_cap β U m he hm hu)
  rw [Fintype.card_fin] at h
  rw [mul_left_comm (2^slotCount n)]
  exact ⟨mul_le_mul_of_nonneg_left h.1 (density_nonneg _ _),
    mul_le_mul_of_nonneg_left h.2 (density_nonneg _ _)⟩

#print axioms XuGap.WardAdaptive.nextMass
#print axioms XuGap.WardAdaptive.seaEntry
#print axioms XuGap.WardAdaptive.nextMass_pos
#print axioms XuGap.WardAdaptive.nextMass_sq
#print axioms XuGap.WardAdaptive.seaEntry_eq
#print axioms XuGap.WardAdaptive.seaEntry_nn
#print axioms XuGap.WardAdaptive.seaEntry_cont
#print axioms XuGap.WardAdaptive.seaEntry_int
#print axioms XuGap.WardAdaptive.compare_mass

end XuGap.WardAdaptive
