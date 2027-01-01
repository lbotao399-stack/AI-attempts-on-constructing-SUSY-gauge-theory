import NativeDelay.Realize

/-! With a common period threshold the cutoff may still depend on the dimension. Retain every period above the threshold, including those omitted by a weight-dependent first choice. -/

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
variable {r : ℕ}

def From (r : ℕ) (tr : Trajectory) (E : Region) (J : Columns) :=
  ∀ d i, r ≤ i → FixedPeriod tr E J d i

def Kept (r : ℕ) (D : Renormalization tr) (E : Region) (J : Columns) :=
  ∀ d i, r ≤ i → ∀ᶠ N in atTop, E d i N → ∀ v, PureWeight d v → D.ren i N v = J d v i N

def After (r : ℕ) (E : Region) :=
  ∀ d i, r ≤ i → ∀ᶠ N in atTop, E d i N

theorem Kept.implements (a : Kept r D E J) : Implements D E J :=
  fun d => (eventually_ge_atTop r).mono fun i f => a d i f

theorem After.release (a : After r E) : Release E :=
  fun d => (eventually_ge_atTop r).mono fun i f => a d i f

theorem From.at_weight (a : From r tr E J) (d : ℕ) :
    ∃ c : Delay, c.first = r ∧ (∀ i N, c.keep (E d) i N → filtered J d i N) ∧
      Uniform tr (c.keep (E d)) (cost d) (reading J d) := by
  letI := queries d
  obtain ⟨g,u⟩ := Countable.exists_injective_nat (Query d)
  have m (i : ℕ) : ∃ k, ∀ N ≥ k, r ≤ i →
      (E d i N → filtered J d i N) ∧ Ready tr (E d) (cost d) (reading J d) g i N := by
    by_cases h : r ≤ i
    · obtain ⟨k,v⟩ := eventually_atTop.mp ((a d i h).1.and ((a d i h).2.ready u))
      exact ⟨k,fun N h _ => v N h⟩
    exact ⟨0,fun _ _ e => (h e).elim⟩
  choose n p using m
  refine ⟨⟨r,n⟩,rfl,fun i N h => (p i N h.2.2 h.2.1).1 h.1,?_⟩
  exact uniform_of_ready (fun i h => (a d i h).2) (fun i N h => (p i N h.2.2 h.2.1).2)

theorem From.delay (a : From r tr E J) :
    ∃ b : ℕ → Delay, (∀ d, (b d).first = r) ∧ Priced tr (restrict E b) J := by
  choose b e h using a.at_weight
  exact ⟨b,e,priced_iff.mpr h⟩

end NativeDelay

#print axioms NativeDelay.Kept.implements
#print axioms NativeDelay.After.release
#print axioms NativeDelay.From.at_weight
#print axioms NativeDelay.From.delay
