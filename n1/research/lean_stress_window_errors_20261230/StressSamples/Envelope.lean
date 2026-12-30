import StressSamples.Dovetail

/-! Cofinal paths through the iterated limits, with the cutoff bound allowed to depend on the period. -/
noncomputable section
open MeasureTheory Filter Topology Set GoT LatticeGap
open scoped ContDiff ComplexConjugate InnerProductSpace
open StressReadings
namespace StressSamples

set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

structure Floor where
  period : ℕ → ℕ
  cutoff : ℕ → ℕ → ℕ

def Above (b : Floor) (i N : ℕ → ℕ) : Prop :=
  ∀ m, b.period m ≤ i m ∧ b.cutoff m (i m) ≤ N m

def EventuallyEvery (Q : (ℕ → ℕ) → (ℕ → ℕ) → Prop) : Prop :=
  ∃ b : Floor, ∀ i N, Above b i N → Q i N

def ArbitrarilyLate (Q : (ℕ → ℕ) → (ℕ → ℕ) → Prop) : Prop :=
  ∀ b : Floor, ∃ i N, StrictMono i ∧ StrictMono N ∧ Above b i N ∧ Q i N

theorem above_both (a b : Floor) :
    ∃ i N : ℕ → ℕ, StrictMono i ∧ StrictMono N ∧ Above a i N ∧ Above b i N := by
  let E (m : ℕ) (u : ℕ × ℕ) := max (a.period m) (b.period m) ≤ u.1
  have h : ∀ m, ∀ᶠ u in orderedTail, E m u := by
    intro m
    rw [orderedTail, eventually_curry_iff]
    exact (eventually_ge_atTop _).mono fun i hi => Eventually.of_forall fun _ => hi
  obtain ⟨i,N,hi,hN,step⟩ :=
    increasing E h (fun m j => max (a.cutoff m j) (b.cutoff m j))
  refine ⟨i,N,hi,hN,fun m => ?_,fun m => ?_⟩
  · exact ⟨le_of_max_le_left (step m).2, le_of_max_le_left (step m).1⟩
  · exact ⟨le_of_max_le_right (step m).2, le_of_max_le_right (step m).1⟩

theorem eventually_late {Q : (ℕ → ℕ) → (ℕ → ℕ) → Prop}
    (h : EventuallyEvery Q) : ArbitrarilyLate Q := by
  obtain ⟨a,ha⟩ := h
  intro b
  obtain ⟨i,N,hi,hN,h1,h2⟩ := above_both a b
  exact ⟨i,N,hi,hN,h2,ha i N h1⟩

theorem threshold {E : ℕ × ℕ → Prop} (h : ∀ᶠ u in orderedTail, E u) :
    ∃ A : ℕ, ∃ B : ℕ → ℕ, ∀ i, A ≤ i → ∀ N, B i ≤ N → E (i,N) := by
  rw [orderedTail, eventually_curry_iff] at h
  obtain ⟨A,hA⟩ := eventually_atTop.mp h
  have b : ∀ i, ∃ B : ℕ, A ≤ i → ∀ N, B ≤ N → E (i,N) := by
    intro i
    by_cases hi : A ≤ i
    · obtain ⟨B,hB⟩ := eventually_atTop.mp (hA i hi)
      exact ⟨B,fun _ => hB⟩
    · exact ⟨0,fun h => (hi h).elim⟩
  choose B hB using b
  exact ⟨A,B,hB⟩

theorem path_floor {J : Type*} (e : J ↪ ℕ) (E : ℕ → J → ℕ × ℕ → Prop)
    (h : ∀ m j, ∀ᶠ u in orderedTail, E m j u) :
    ∃ b : Floor, ∀ i N, Above b i N → ∀ m j, e j ≤ m → E m j (i m,N m) := by
  have tails (m : ℕ) : ∀ᶠ u in orderedTail, ∀ j, e j ≤ m → E m j u := by
    have finite : (e ⁻¹' Set.Iic m).Finite := (Set.finite_Iic m).preimage e.injective.injOn
    exact (eventually_all_finite finite).mpr fun j _ => h m j
  choose A B hb using fun m => threshold (tails m)
  exact ⟨⟨A,B⟩,fun i N p m => hb m _ (p m).1 _ (p m).2⟩

#print axioms StressSamples.Floor
#print axioms StressSamples.Above
#print axioms StressSamples.EventuallyEvery
#print axioms StressSamples.ArbitrarilyLate
#print axioms StressSamples.above_both
#print axioms StressSamples.eventually_late
#print axioms StressSamples.threshold
#print axioms StressSamples.path_floor

end StressSamples
