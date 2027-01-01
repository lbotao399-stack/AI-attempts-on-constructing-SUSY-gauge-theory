import ReadingFit.Equation

/-! Pull both kinds of coefficient from the same lower fit. No value at field weight zero will be used. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix
open ReadingFit
namespace LevelFlow

variable {V : ℕ → Type} [∀ n, AddCommGroup (V n)] [∀ n, Module ℂ (V n)]
  {X : Type} [AddCommGroup X] [Module ℂ X]

variable (T : Tests X V) (B : Family V X) {s : ℕ}

def mainBlock (n : ℕ) := T.diagonal (T.build B (n-1)) n (B n)

def restBlock (n : ℕ) := T.lower (T.build B (n-1)) n (B n)

theorem main_regular (h : T.works B s) {n : ℕ} (p : 0 < n) (a : n ≤ s) :
    Bijective (mainBlock T B n) := by
  cases n with
  | zero => omega
  | succ k => exact h k a

theorem main_spin (h : T.works B s) (g : T.symmetry B s)
    {n : ℕ} (p : 0 < n) (a : n ≤ s) (v : V n) :
    mainBlock T B n (T.spin n v) = T.spin n (mainBlock T B n v) := by
  cases n with
  | zero => omega
  | succ k => exact (T.matrices h g a v).2

theorem rest_spin (h : T.works B s) (g : T.symmetry B s)
    {n : ℕ} (p : 0 < n) (a : n ≤ s) (v : V n) (z : Menu false n) :
    restBlock T B n (T.spin n v) z = T.spin (level z) (restBlock T B n v z) := by
  cases n with
  | zero => omega
  | succ k => exact congrFun (T.matrices h g a v).1 z

end LevelFlow

#print axioms LevelFlow.main_regular
#print axioms LevelFlow.main_spin
#print axioms LevelFlow.rest_spin
