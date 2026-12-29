import EnergyPair.ExplicitTimes
import EnergyPair.ScalarRegulators
import EnergyPair.Experiments

/-!
An explicit scalar test at finite regulator indices. The filtered
norm matrix uses the same word Gram as the origin subtraction.
No assumption of positivity of a regulator Gram is needed here.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate Polynomial
namespace XuGap.EnergyPair

set_option maxHeartbeats 1000000

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {J : JointSpectrum H}
    {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ]
    {Z : ContinuumSector J Λ ι} {F : PointMultiplet Z.fields.susy V τ}
    (C : MultipletChart Z F)
    {I : Type*} {L : Filter I}
    {M : ℕ → Mat ι} {i j : ι} {m : ℕ} {b : ℝ}

variable (Z) in
theorem explicit_iff (M : ℕ → Mat ι) (i j : ι) (m : ℕ) (b : ℝ) :
    measuredBounds (fun n => discrepancy (gram Z) (M n) i j)
      (wordTimes (gram Z) (timeFilter m)) b ↔ experimentBound (gram Z) M i j m b := by
  constructor
  · intro h
    obtain ⟨P,p⟩ := polynomials m
    exact ⟨P,p,replace_gram (explicit_times Z m) (times_limit Z p) h⟩
  rintro ⟨P,p,h⟩
  exact replace_gram (times_limit Z p) (explicit_times Z m) h

/-- Uses only scalar matrices, two actual origin labels, the integer
order of the test and the bound. All time shifts depend just on m,n. -/
def wordTest (L : Filter I) (U N : ℕ → I → Mat ι) (i j : ι) (m : ℕ) (b : ℝ) : Prop :=
  regulatorBounds L (fun n r => discrepancy (U n r) (N n r) i j)
    (fun n r => wordTimes (U n r) (timeFilter m) n) b

variable (Z) in
theorem word_test_iff [L.NeBot] {U N : ℕ → I → Mat ι}
    (hd : ∀ n u v, Tendsto (fun r => U n r u v) L (𝓝 (gram Z u v)))
    (hm : ∀ n u v, Tendsto (fun r => N n r u v) L (𝓝 (M n u v))) (i j : ι) (m : ℕ) (b : ℝ) :
    wordTest L U N i j m b ↔ experimentBound (gram Z) M i j m b := by
  exact (regulator_iff (subtraction_limit hd hm i j)
    (time_entry_limit hd (timeFilter m)) b).trans (explicit_iff Z M i j m b)

theorem wordTest_result [L.NeBot] {U N : ℕ → I → Mat ι}
    {D : ℕ → CoreField J.resolution.smooth} {P : ℝ → H →L[ℂ] H}
    (w : Sampled D P)
    (hd : ∀ n u v, Tendsto (fun r => U n r u v) L (𝓝 (gram Z u v)))
    (hm : ∀ n u v, Tendsto (fun r => N n r u v) L (𝓝 (capture Z D n u v)))
    (a : V) (m : ℕ) (b : ℝ) :
    wordTest L U N (C.label false a) (C.label true a) m b ↔
    ∃! R : H →L[ℂ] H, ‖R‖ ≤ b ∧ ∀ c, 0 < c → P c - C.full a c = J.restore m R c :=
  (word_test_iff Z hd hm _ _ _ _).trans (sampled_iff C w a m b)

#print axioms XuGap.EnergyPair.explicit_iff
#print axioms XuGap.EnergyPair.wordTest
#print axioms XuGap.EnergyPair.word_test_iff
#print axioms XuGap.EnergyPair.wordTest_result

end XuGap.EnergyPair
