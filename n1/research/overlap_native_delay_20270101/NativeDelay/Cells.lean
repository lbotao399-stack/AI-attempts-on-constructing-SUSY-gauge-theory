import NativeDelay.Span
import NativeBound.Build

/-! The simultaneous terminal filtration is kept separate from the asymptotic price of each word. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix
open ReadingFit
open LatticeGap (Raw Label)
open LatticeCharacter LevelFlow
open LatticeGap (Trajectory Renormalization)
open LatticeDag.OneMap OrderedIndex
open NativeFlow
open NativeBound
namespace NativeDelay

open LatticeGap (Factor wordWeight polyDim)
open LatticeDag.Symmetry (coeffL)
open WeightTurn
variable {tr : Trajectory} {s : ℕ → ℕ → Prop} {J : Columns} {d i N : ℕ} {v : Label}
variable {E : Region} {b : ℕ → Delay} {D : Renormalization tr}

def Costed (tr : Trajectory) (E : Region) (J : Columns) (d : ℕ) :=
  (∀ i N, E d i N → filtered J d i N) ∧ Uniform tr (E d) (cost d) (reading J d)

theorem priced_iff : Priced tr E J ↔ ∀ d, Costed tr E J d := by
  constructor
  · intro a m
    refine ⟨fun i N h v p => (a m v p).1 i N h,?_⟩
    rintro ⟨k,γ,l⟩ ε p
    obtain ⟨C,b⟩ := (a m _ (roster_pure m k)).2 γ l ε p
    refine ⟨|C|,abs_nonneg C,fun i N e => ?_⟩
    change ‖coeffL l (J m (roster m k) i N γ)‖ ≤ |C| * tr.a N ^ (exponent m γ l - ε)
    rw [budget_eq]
    exact (b i N e).trans
      (mul_le_mul_of_nonneg_right (le_abs_self C) (Real.rpow_nonneg (tr.a_pos _).le _))
  · intro a m v p
    exact ⟨fun i N e => (a m).1 i N e v p,fun γ l _ e => uniform_label (a m).2 p γ l e⟩

def FixedPeriod (tr : Trajectory) (E : Region) (J : Columns) (d i : ℕ) :=
  (∀ᶠ N in atTop, E d i N → filtered J d i N) ∧ Fine tr (E d) (cost d) (reading J d) i

def LocalPrices (tr : Trajectory) (E : Region) (J : Columns) :=
  ∀ d, ∀ᶠ i in atTop, FixedPeriod tr E J d i

def restrict (E : Region) (b : ℕ → Delay) : Region := fun d => (b d).keep (E d)

theorem keep_late (E : Region) (b : ℕ → Delay) (d : ℕ) :
    ∀ᶠ i in atTop, ∀ᶠ N in atTop, restrict E b d i N ↔ E d i N := by
  filter_upwards [eventually_ge_atTop (b d).first] with i iw
  filter_upwards [eventually_ge_atTop ((b d).cutoff i)] with N nw
  exact ⟨fun t => t.1,fun h => ⟨h,iw,nw⟩⟩

theorem restrict_release (a : Release E) (b : ℕ → Delay) : Release (restrict E b) := by
  intro d
  filter_upwards [a d,keep_late E b d] with i h g
  filter_upwards [h,g] with N e k
  exact k.mpr e

end NativeDelay

#print axioms NativeDelay.priced_iff
#print axioms NativeDelay.keep_late
#print axioms NativeDelay.restrict_release
