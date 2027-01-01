import TargetContactJets.Final
import TargetWardExponential.Separated

/-! Read each nonempty word on its own joint compact test. A missing entry is zero. Arity is checked before any choice of coefficients. -/

namespace TargetWardExponential
noncomputable section
open Finset TargetGradedClusters
open scoped ComplexConjugate
variable {J : Type*} [LinearOrder J]
variable (p : J → Bool)
open TargetContactJets TargetPlaneJets
open scoped ContDiff
variable {ι : Type*} {d : ι → ℕ}
structure Column (d : ι → ℕ) (k : ℕ) where
  label : ι
  arity : d label + 1 = k
  budget : ℤ
  test : Local (d label) → ℂ
  smooth : ContDiff ℝ ∞ test
  compact : HasCompactSupport test

abbrev Sheet (d : ι → ℕ) (J : Type*) :=
  (s : Finset J) → Option (Column d s.card)

def evalColumn (u : Data d) {k : ℕ} (a : Column d k) :=
  diagonal u a.label a.budget a.test

def numbers (K : Sheet d J) (u : Data d) : Table J := fun s =>
  match K s with
  | none => 0
  | some a => evalColumn u a

omit [LinearOrder J] in
theorem unused {K : Sheet d J} {s : Finset J} (e : K s = none) (u : Data d) :
    numbers K u s = 0 := by simp [numbers,e]

omit [LinearOrder J] in
theorem used {K : Sheet d J} {s : Finset J} {a : Column d s.card}
    (e : K s = some a) (u : Data d) : numbers K u s = evalColumn u a := by
  simp [numbers,e]

omit [LinearOrder J] in
theorem no_small (K : Sheet d J) {u : Data d} (z : NoSingleton u) :
    Clustered (numbers K u) := by
  intro s h
  cases e : K s with
  | none => exact unused e u
  | some a =>
    rw [used e]
    have := a.arity
    exact singleton_zero u z a.label (by omega) _ _

def EvenTests (K : Sheet d J) :=
  ∀ s a, K s = some a → parity p s = 1

omit [LinearOrder J] in
theorem even_tests {K : Sheet d J} (b : EvenTests p K) (u : Data d) :
    Pure p (numbers K u) := by
  intro s e
  cases z : K s with
  | none => exact (e (unused z _)).elim
  | some a => exact b s a z

def AwayOn (D : Finset J) (K : Sheet d J) :=
  ∀ s, Crosses D s → ∀ a, K s = some a →
    ∀ x, together (d a.label) x ∉ tsupport a.test

omit [LinearOrder J] in
theorem separated_tests {K : Sheet d J} {D : Finset J} (b : AwayOn D K) (u : Data d) :
    Separate D (numbers K u) := by
  intro s c
  cases z : K s with
  | none => exact unused z u
  | some a =>
    rw [used z]
    exact away _ _ _ (b s c a z)

end
end TargetWardExponential

#print axioms TargetWardExponential.Column
#print axioms TargetWardExponential.Sheet
#print axioms TargetWardExponential.evalColumn
#print axioms TargetWardExponential.numbers
#print axioms TargetWardExponential.unused
#print axioms TargetWardExponential.used
#print axioms TargetWardExponential.no_small
#print axioms TargetWardExponential.EvenTests
#print axioms TargetWardExponential.even_tests
#print axioms TargetWardExponential.AwayOn
#print axioms TargetWardExponential.separated_tests
