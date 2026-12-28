import RawMass

/-!
# Measurable microscopic operator columns at fixed cutoff
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1350000
set_option maxRecDepth 4000

open Finset Submodule Module
open XuGap.MagneticFock947
open XuGap.ActualFiniteSU2OverlapU01 (Site Slot Op Config)
variable {n : ℕ}
open Filter Topology MeasureTheory Real
open scoped ContDiff
open XuGap.MagneticMixedDerivatives947 (MagCoord)
variable {ρ : ℝ} {K : ℕ} {x y : MagCoord}
open XuGap.ActualFiniteSU2OverlapU01 (linkMeasure)
variable {S : MagneticScales} {b : Micro S}
local instance (S : MagneticScales) : NeZero S.n := ⟨S.hn.ne'⟩
local instance (a : Micro S) : NeZero a.side := ⟨(micro_side a).ne'⟩
local instance (n : ℕ) : IsProbabilityMeasure (linkMeasure n) := by unfold linkMeasure; infer_instance

set_option synthInstance.maxHeartbeats 200000
open scoped Classical
theorem ket_strong (n : ℕ) [NeZero n] : StronglyMeasurable (fun U : Config n => fineKet U) := by
  letI : MeasurableSpace (State n) := borel _
  letI : BorelSpace (State n) := ⟨rfl⟩
  apply Measurable.stronglyMeasurable
  apply measurable_of_isClosed
  intro t h
  rcases t.eq_empty_or_nonempty with e | e
  · simp [e]
  have a : (fun U : Config n => fineKet U) ⁻¹' t = (fun U : Config n => Metric.infDist (fineKet U) t) ⁻¹' {0} := by
    ext U
    exact h.mem_iff_infDist_zero e
  rw [a]
  exact (measurable_reading _ (Metric.continuous_infDist_pt t)) (measurableSet_singleton _)

def observables (n : ℕ) : Submodule ℂ (Config n → State n →L[ℂ] State n) where
  carrier := {T | StronglyMeasurable T ∧ ∃ D : ℝ, ∀ U, ‖T U‖ ≤ D}
  zero_mem' := ⟨stronglyMeasurable_const,0,fun U => by simp⟩
  add_mem' := by
    rintro f g ⟨h,C,p⟩ ⟨u,D,q⟩
    exact ⟨h.add u,C+D,fun U => (norm_add_le (f U) (g U)).trans (add_le_add (p U) (q U))⟩
  smul_mem' := by
    rintro k f ⟨h,C,p⟩
    refine ⟨(show StronglyMeasurable (fun _ : Config n => k) from stronglyMeasurable_const).smul h,‖k‖*C,fun U => ?_⟩
    exact (norm_smul_le k (f U)).trans (mul_le_mul_of_nonneg_left (p U) (norm_nonneg k))

def rawMass (b : Micro S) (f : MagCoord → ℝ) : observables b.side :=
  ⟨fun _ => LinearMap.toContinuousLinearMap (chiralSum b.mass (testAt b.side f)),
    stronglyMeasurable_const,_,fun _ => le_rfl⟩

def rawUnit (n : ℕ) : observables n :=
  ⟨fun _ => ContinuousLinearMap.id ℂ (State n),stronglyMeasurable_const,_,fun _ => le_rfl⟩

theorem raw_meas (T : observables n) : StronglyMeasurable T.val := T.property.1

theorem raw_bound (T : observables n) : ∃ D : ℝ, 0 ≤ D ∧ ∀ U, ‖T.val U‖ ≤ D := by
  obtain ⟨D,h⟩ := T.property.2
  exact ⟨max 0 D,le_max_left _ _,fun U => (h U).trans (le_max_right _ _)⟩

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.ket_strong
#print axioms XuGap.MagneticGrid.raw_meas
#print axioms XuGap.MagneticGrid.raw_bound
