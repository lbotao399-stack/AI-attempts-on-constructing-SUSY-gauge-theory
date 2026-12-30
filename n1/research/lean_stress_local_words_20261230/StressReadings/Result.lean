import StressReadings.Access
import StressReadings.Mixture

/-! A fixed countable Euclidean test for the full stress translation node and its sector version. -/
noncomputable section
open LatticeDag.Sectors
open MeasureTheory Filter Topology Set GoT XuGap LatticeGap LatticeGap.U13
open scoped ContDiff ComplexConjugate InnerProductSpace
namespace StressReadings

set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

variable {P : Programme}

theorem observed_iff (tie : P.Tie) (s : Selection P.R)
    (hf : Fields (P.limit s).T) (S : Sampling (P.limit s).T)
    {r : (P.limit s).T.L → Label} (hr : Function.RightInverse r (P.limit s).read)
    (e : Slot S ↪ ℕ) :
    Tendsto (observed S r e s.S) atTop (𝓝 0) ↔ StressCharge (P.limit s).T :=
  (serial_iff e (estimate_limit tie s hf hr S)).trans (square_iff S (whole _) hf).symm

theorem observed_ae (tie : P.Tie) (s : Selection P.R)
    (hf : Fields (P.limit s).T) (S : Sampling (P.limit s).T)
    {r : (P.limit s).T.L → Label} (hr : Function.RightInverse r (P.limit s).read)
    (e : Slot S ↪ ℕ) {D : Decomposition (P.limit s).T} (ha : Averages D)
    (hF : ∀ᵐ a ∂D.μ, Fields (D.F a).theory) :
    Tendsto (observed S r e s.S) atTop (𝓝 0) ↔ ∀ᵐ a ∂D.μ, StressCharge (D.F a).theory :=
  (observed_iff tie s hf S hr e).trans (charge_transfer S hf ha hF)

/-- Fix the table, representatives and numbering before imposing any vanishing test. -/
theorem translates_iff (tie : P.Tie) (fo : P.FieldOperators)
    (S : ∀ s, Sampling (P.limit s).T) (r : ∀ s, (P.limit s).T.L → Label)
    (hr : ∀ s, Function.RightInverse (r s) (P.limit s).read)
    (e : ∀ s, Slot (S s) ↪ ℕ) :
    P.StressTranslates ↔ ∀ s, EnergyZero (P.limit s).T →
      Tendsto (observed (S s) (r s) (e s) s.S) atTop (𝓝 0) :=
  forall_congr' fun s => imp_congr_right fun _ => (observed_iff tie s (fo s).2 _ (hr s) _).symm

/-- The supplied array can be arbitrary away from this menu. Even on the menu it suffices
to give a tail at each center, with no uniform index. -/
theorem fixed_readings (tie : P.Tie) (fo : P.FieldOperators) :
    ∃ (S : ∀ s, Sampling (P.limit s).T) (r : ∀ s, (P.limit s).T.L → Label)
      (e : ∀ s, Slot (S s) ↪ ℕ),
      (∀ s, Function.RightInverse (r s) (P.limit s).read) ∧
      (∀ s, Countable (Places (S s) × ℕ)) ∧
      ∀ B : Selection P.R → Schwinger,
        (∀ s p, ∀ᶠ m in atTop, access (S s) (r s) s.S p m = access (S s) (r s) (B s) p m) →
        (P.StressTranslates ↔ ∀ s, EnergyZero (P.limit s).T →
          Tendsto (observed (S s) (r s) (e s) (B s)) atTop (𝓝 0)) := by
  let S := fun s => Classical.choice (sampling_exists _ (fo s).1)
  let e := fun s => Classical.choice (numbering (Slot (S s)))
  refine ⟨S,representative tie,e,representative_spec tie,?_,?_⟩
  · intro s
    letI := places_countable (S s)
    infer_instance
  · intro B h
    rw [translates_iff tie fo S _ (representative_spec tie) e]
    refine forall_congr' fun s => imp_congr_right fun _ => ?_
    rw [observed_replace tie s (S s) _ (e s) (h s)]

#print axioms StressReadings.observed_iff
#print axioms StressReadings.observed_ae
#print axioms StressReadings.translates_iff
#print axioms StressReadings.fixed_readings

end StressReadings
