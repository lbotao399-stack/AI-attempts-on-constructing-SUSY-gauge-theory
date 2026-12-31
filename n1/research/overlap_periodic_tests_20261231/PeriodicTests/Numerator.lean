import PeriodicTests.Profile
import PeriodicTests.Probability
import PeriodicTests.Labels

/-! A one-sided comparison before division on P, for probability profiles and a fixed spanning family. -/

noncomputable section
open Filter Topology Function GoT LatticeGap LatticeGap.Xi
open LatticeDag LatticeDag.Split LatticeDag.ChargeWitness
namespace PeriodicTests

open LatticeDag.Xi

variable {P : Programme} (X : Auxiliary P)

/-- Keep the actual P integral, including the mean subtraction on A. -/
def numerator (i N : ℕ) (l : Word Label) : ℂ :=
  Magnetic.integral (P.tr.β i N) 0 fun U => (l.map fun p => X.field i N p.1 p.2 U).prod

def ZP (i N : ℕ) := (Magnetic.vacuum (X.size N) (P.tr.β i N) 0).re

theorem divide (i N : ℕ) (l : Word Label) :
    X.corr i N l = numerator X i N l / (ZP X i N : ℂ) := by
  have vi := vacuum_real (n := X.size N) (P.tr.β i N)
  rw [show (ZP X i N : ℂ) = Magnetic.vacuum (X.size N) (P.tr.β i N) 0 from
    Complex.ext rfl (by simp [vi])]
  rfl

theorem positive_Z {X : Auxiliary P} (pair : TwistedPair X) :
    ∀ᶠ i in atTop, ∀ᶠ N in atTop, 0 < ZP X i N := by
  obtain ⟨_, _, h⟩ := pair
  exact h.mono fun _ hi => hi.mono fun _ hN => hN.1

theorem reading_iff {i N : ℕ} (l : Word Label) (c : ℂ) (C : ℝ) (hp : 0 < ZP X i N) :
    (c * X.corr i N l).re ≤ C ↔ (c * numerator X i N l).re ≤ C * ZP X i N := by
  rw [divide, ← mul_div_assoc, Complex.div_ofReal_re, div_le_iff₀ hp]

/-- Each inequality concerns one list of labels, one list of nonnegative unit-integral
tests, and one of three fixed real-linear readings of the numerator. -/
def Upper (G : Set Label) : Prop :=
  ∀ k : ℕ, 0 < k → ∀ V : Fin k → Label, (∀ j, V j ∈ G) →
    ∀ f : Fin k → Test, (∀ j, ProbabilityTest (f j)) → SepP X.d (List.ofFn f) →
    ∀ c ∈ ({1, Complex.I, -(1 + Complex.I)} : Set ℂ),
    ∃ C : ℝ, ∀ᶠ i in atTop, ∀ᶠ N in atTop,
      (c * numerator X i N (List.ofFn fun j => (V j, f j))).re ≤ C * ZP X i N

theorem budget_empty : Budget (fun i N => X.corr i N []) := by
  refine ⟨1, Eventually.of_forall fun i => Eventually.of_forall fun N => ?_⟩
  change ‖Magnetic.vacuum (X.size N) (P.tr.β i N) 0 / Magnetic.vacuum (X.size N) (P.tr.β i N) 0‖ ≤ (1 : ℝ)
  by_cases z : Magnetic.vacuum (X.size N) (P.tr.β i N) 0 = 0
  · simp [z]
  · simp [div_self z]

end PeriodicTests

#print axioms PeriodicTests.divide
#print axioms PeriodicTests.positive_Z
#print axioms PeriodicTests.reading_iff
#print axioms PeriodicTests.budget_empty
