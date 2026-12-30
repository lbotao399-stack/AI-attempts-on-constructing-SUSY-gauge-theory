import StressSamples.Perturb
import StressSamples.NoList

/-! With the original field and tie premises, even one successful admissible report on arbitrarily late paths suffices. -/
noncomputable section
open LatticeDag.Sectors
open MeasureTheory Filter Topology Set GoT XuGap LatticeGap LatticeGap.U13
open scoped ContDiff ComplexConjugate InnerProductSpace
open StressReadings
namespace StressSamples

set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

variable {P : Programme}

theorem sharp_test (tie : P.Tie) (s : Selection P.R)
    (hf : Fields (P.limit s).T) (S : Sampling (P.limit s).T)
    {r : (P.limit s).T.L → Label} (hr : Function.RightInverse r (P.limit s).read)
    (e : Places S ↪ ℕ) (j : Slot S ↪ ℕ) :
    (StressCharge (P.limit s).T ↔
      ArbitrarilyLate (fun i N => OneReport S j (menu P s S r e i N))) ∧
    (StressCharge (P.limit s).T ↔
      EventuallyEvery (fun i N => AllReports S j (menu P s S r e i N))) := by
  have f := all_of_charge tie s hf S hr e j
  have g := charge_of_one tie s hf S hr e j
  exact ⟨⟨fun h => cofinal_one_of_all (f h),g⟩,⟨f,fun h => g (cofinal_one_of_all h)⟩⟩

theorem robust_ae (tie : P.Tie) (s : Selection P.R)
    (hf : Fields (P.limit s).T) (S : Sampling (P.limit s).T)
    {r : (P.limit s).T.L → Label} (hr : Function.RightInverse r (P.limit s).read)
    (e : Places S ↪ ℕ) (j : Slot S ↪ ℕ) {D : Decomposition (P.limit s).T} (ha : Averages D)
    (hF : ∀ᵐ a ∂D.μ, Fields (D.F a).theory) :
    ArbitrarilyLate (fun i N => OneReport S j (menu P s S r e i N)) ↔
      ∀ᵐ a ∂D.μ, StressCharge (D.F a).theory :=
  (sharp_test tie s hf S hr e j).1.symm.trans (charge_transfer S hf ha hF)

/-- The two injections, label representatives and tables are fixed before the floors or errors. -/
theorem programme_test (tie : P.Tie) (fo : P.FieldOperators) :
    ∃ (S : ∀ s, Sampling (P.limit s).T) (r : ∀ s, (P.limit s).T.L → Label)
      (e : ∀ s, Places (S s) ↪ ℕ) (j : ∀ s, Slot (S s) ↪ ℕ),
      (∀ s, Function.RightInverse (r s) (P.limit s).read) ∧
      (P.StressTranslates ↔ ∀ s, EnergyZero (P.limit s).T →
        ArbitrarilyLate (fun i N => OneReport (S s) (j s) (menu P s (S s) (r s) (e s) i N))) ∧
      (P.StressTranslates ↔ ∀ s, EnergyZero (P.limit s).T →
        EventuallyEvery (fun i N => AllReports (S s) (j s) (menu P s (S s) (r s) (e s) i N))) := by
  let S := fun s => Classical.choice (sampling_exists _ (fo s).1)
  let r := representative tie
  let e := fun s =>
    letI := places_countable (S s)
    Classical.choice (numbering (Places (S s)))
  let j := fun s => Classical.choice (numbering (Slot (S s)))
  refine ⟨S,r,e,j,representative_spec tie,?_,?_⟩
  · exact forall_congr' fun s => imp_congr_right fun _ =>
      (sharp_test tie s (fo s).2 (S s) (representative_spec tie s) (e s) (j s)).1
  · exact forall_congr' fun s => imp_congr_right fun _ =>
      (sharp_test tie s (fo s).2 (S s) (representative_spec tie s) (e s) (j s)).2

#print axioms StressSamples.sharp_test
#print axioms StressSamples.robust_ae
#print axioms StressSamples.programme_test

end StressSamples
