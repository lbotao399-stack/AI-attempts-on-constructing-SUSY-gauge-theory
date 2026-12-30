import StressSamples.Finite

/-! The size bounds can be removed from the statement by a cofinal quantifier. -/
noncomputable section
open LatticeDag.Sectors
open MeasureTheory Filter Topology Set GoT XuGap LatticeGap LatticeGap.U13
open scoped ContDiff ComplexConjugate InnerProductSpace
open StressReadings
namespace StressSamples

set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

variable {P : Programme}

theorem every_of_charge (tie : P.Tie) (s : Selection P.R)
    (hf : Fields (P.limit s).T) (S : Sampling (P.limit s).T)
    {r : (P.limit s).T.L → Label} (hr : Function.RightInverse r (P.limit s).read)
    (e : Places S ↪ ℕ) (j : Slot S ↪ ℕ) (h : StressCharge (P.limit s).T) :
    EventuallyEvery (testPath P s S r e j) := by
  obtain ⟨b,hb⟩ := path_constant tie s hf S hr e j
  exact ⟨b,fun i N hi => (hb i N hi).mpr h⟩

theorem charge_of_late (tie : P.Tie) (s : Selection P.R)
    (hf : Fields (P.limit s).T) (S : Sampling (P.limit s).T)
    {r : (P.limit s).T.L → Label} (hr : Function.RightInverse r (P.limit s).read)
    (e : Places S ↪ ℕ) (j : Slot S ↪ ℕ) (h : ArbitrarilyLate (testPath P s S r e j)) :
    StressCharge (P.limit s).T := by
  obtain ⟨b,hb⟩ := path_constant tie s hf S hr e j
  obtain ⟨i,N,_,_,hi,step⟩ := h b
  exact (hb i N hi).mp step

theorem charge_iff_every (tie : P.Tie) (s : Selection P.R)
    (hf : Fields (P.limit s).T) (S : Sampling (P.limit s).T)
    {r : (P.limit s).T.L → Label} (hr : Function.RightInverse r (P.limit s).read)
    (e : Places S ↪ ℕ) (j : Slot S ↪ ℕ) :
    StressCharge (P.limit s).T ↔ EventuallyEvery (testPath P s S r e j) :=
  ⟨every_of_charge tie s hf S hr e j,fun h => charge_of_late tie s hf S hr e j (eventually_late h)⟩

theorem charge_iff_late (tie : P.Tie) (s : Selection P.R)
    (hf : Fields (P.limit s).T) (S : Sampling (P.limit s).T)
    {r : (P.limit s).T.L → Label} (hr : Function.RightInverse r (P.limit s).read)
    (e : Places S ↪ ℕ) (j : Slot S ↪ ℕ) :
    StressCharge (P.limit s).T ↔ ArbitrarilyLate (testPath P s S r e j) :=
  ⟨fun h => eventually_late (every_of_charge tie s hf S hr e j h),charge_of_late tie s hf S hr e j⟩

theorem late_iff_ae (tie : P.Tie) (s : Selection P.R)
    (hf : Fields (P.limit s).T) (S : Sampling (P.limit s).T)
    {r : (P.limit s).T.L → Label} (hr : Function.RightInverse r (P.limit s).read)
    (e : Places S ↪ ℕ) (j : Slot S ↪ ℕ) {D : Decomposition (P.limit s).T} (ha : Averages D)
    (hF : ∀ᵐ a ∂D.μ, Fields (D.F a).theory) :
    ArbitrarilyLate (testPath P s S r e j) ↔ ∀ᵐ a ∂D.μ, StressCharge (D.F a).theory :=
  (charge_iff_late tie s hf S hr e j).symm.trans (charge_transfer S hf ha hF)

theorem translates_late (tie : P.Tie) (fo : P.FieldOperators)
    (S : ∀ s, Sampling (P.limit s).T) (r : ∀ s, (P.limit s).T.L → Label)
    (hr : ∀ s, Function.RightInverse (r s) (P.limit s).read)
    (e : ∀ s, Places (S s) ↪ ℕ) (j : ∀ s, Slot (S s) ↪ ℕ) :
    P.StressTranslates ↔ ∀ s, EnergyZero (P.limit s).T →
      ArbitrarilyLate (testPath P s (S s) (r s) (e s) (j s)) :=
  forall_congr' fun s => imp_congr_right fun _ =>
    charge_iff_late tie s (fo s).2 (S s) (hr s) (e s) (j s)

#print axioms StressSamples.every_of_charge
#print axioms StressSamples.charge_of_late
#print axioms StressSamples.charge_iff_every
#print axioms StressSamples.charge_iff_late
#print axioms StressSamples.late_iff_ae
#print axioms StressSamples.translates_late

end StressSamples
