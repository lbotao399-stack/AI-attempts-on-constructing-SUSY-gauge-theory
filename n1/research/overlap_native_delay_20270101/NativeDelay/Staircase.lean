import NativeDelay.Truncate
import NativeDelay.Agreement

/-! A single nondecreasing truncation schedule. It can include other period conditions and preserve a prescribed finite dimension even before the first successful period. -/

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
variable {r : ℕ} {B : Label →ₗ[ℂ] Raw} {D' : Renormalization tr}

def Rising (k : ℕ) (m : ℕ → ℕ) : Prop :=
  (∀ i, k ≤ m i) ∧ Monotone m ∧ Tendsto m atTop atTop

theorem staircase (k : ℕ) {P : ℕ → ℕ → Prop} (a : ∀ n, ∀ᶠ i in atTop, P n i) :
    ∃ m : ℕ → ℕ, Rising k m ∧ ∀ᶠ i in atTop, P (m i) i := by
  classical
  choose n h using fun d => eventually_atTop.mp (a d)
  let f := fun i => Nat.findGreatest (fun d => n d ≤ i) i
  refine ⟨fun i => max k (f i),⟨fun _ => le_max_left _ _,?_,?_⟩,?_⟩
  · intro i j e
    exact max_le_max le_rfl (Nat.findGreatest_mono (fun d p => le_trans p e) e)
  · apply tendsto_atTop.2
    intro d
    filter_upwards [eventually_ge_atTop d,eventually_ge_atTop (n d)] with i u v
    exact le_max_of_le_right (Nat.le_findGreatest (P := fun d => n d ≤ i) u v)
  filter_upwards [eventually_ge_atTop k,eventually_ge_atTop (n k)] with i p q
  have e : k ≤ f i := Nat.le_findGreatest (P := fun d => n d ≤ i) p q
  rw [max_eq_right e]
  exact h _ _ (Nat.findGreatest_spec (P := fun d => n d ≤ i) p q)

def Together (D D' : Renormalization tr) :=
  ∀ᶠ i in atTop, ∀ᶠ N in atTop, D.ren i N = D'.ren i N

theorem Together.common (a : Together D D') : Common D D' := by
  filter_upwards [a] with i h
  intro w
  filter_upwards [h] with N p
  rw [p]

theorem protect (a : Implements D E J) (c : Implements D' E J) (e : Release E)
    (k : ℕ) {P : ℕ → ℕ → Prop} (b : ∀ n, ∀ᶠ i in atTop, P n i) :
    ∃ m, Rising k m ∧ (∀ᶠ i in atTop, P (m i) i) ∧
      Together (truncate D m) (truncate D' m) := by
  obtain ⟨m,q,h⟩ := staircase k fun n => (b n).and (a.agree c e n)
  refine ⟨m,q,h.mono fun _ v => v.1,?_⟩
  filter_upwards [h] with i p
  filter_upwards [p.2] with N r
  exact LinearMap.ext fun v => r _ (window_dim _ v)

theorem Rising.preserve {m : ℕ → ℕ} {k : ℕ} (p : Rising k m)
    (D : Renormalization tr) (a : v ∈ Label.dim k) (i N : ℕ) :
    (truncate D m).ren i N v = D.ren i N v :=
  congrArg (D.ren i N) (window_fixes (dim_mono (p.1 i) a))

end NativeDelay

#print axioms NativeDelay.staircase
#print axioms NativeDelay.Together.common
#print axioms NativeDelay.protect
#print axioms NativeDelay.Rising.preserve
