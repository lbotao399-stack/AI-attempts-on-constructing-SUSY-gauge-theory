import NativeDelay.Query

/-! Turn the countable prices into a bound for every complex label, with the constant allowed to depend on that label. -/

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

theorem uniform_cost (a : Uniform tr s (cost d) (reading J d)) (k : Slot d)
    (γ : Jet) (l : Word) {ε : ℝ} (p : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i N, s i N → ‖monitor J d i N γ l (basis d k)‖ ≤
      C * tr.a N ^ canonical d γ.length (wordWeight l) ε := by
  obtain ⟨C,c,h⟩ := a (k,γ,l) ε p
  refine ⟨C,c,fun i N b => ?_⟩
  rw [← budget_eq d γ l ε,measured]
  exact h i N b

theorem uniform_label (a : Uniform tr s (cost d) (reading J d)) (p : PureWeight d v)
    (γ : Jet) (l : Word) {ε : ℝ} (e : 0 < ε) :
    ∃ C : ℝ, ∀ i N, s i N → ‖coeffL l (J d v i N γ)‖ ≤
      C * tr.a N ^ canonical d γ.length (wordWeight l) ε := by
  let x : LevelFlow.Field d := ⟨v,(pure_iff d v).mp p⟩
  choose C _ h using fun k => uniform_cost a k γ l e
  refine ⟨(∑ k, C k) * ‖x‖,fun i N u => ?_⟩
  refine (basis_cost (monitor J d i N γ l) x).trans ?_
  conv_rhs => rw [mul_right_comm,Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (Finset.sum_le_sum fun k _ => h k i N u) (norm_nonneg x)

def filtered (J : Columns) (d i N : ℕ) : Prop :=
  ∀ v, PureWeight d v → ∀ γ, J d v i N γ ∈ polyDim (d - 2 * γ.length)

theorem filtered_iff :
    filtered J d i N ↔ ∀ k : Slot d, ∀ γ,
      J d (roster d k) i N γ ∈ polyDim (d - 2 * γ.length) := by
  refine ⟨fun h k => h _ (roster_pure d k),fun h v p γ => ?_⟩
  have a := (pure_iff d v).mp p
  rw [← exact_span] at a
  clear p
  induction a using Submodule.span_induction with
  | mem u e =>
    obtain ⟨k,rfl⟩ := e
    exact h k γ
  | zero =>
    rw [map_zero,Pi.zero_apply,Pi.zero_apply,Finsupp.zero_apply]
    exact zero_mem _
  | add x y _ _ l r =>
    rw [map_add,Pi.add_apply,Pi.add_apply,Finsupp.add_apply]
    exact add_mem l r
  | smul c x _ h =>
    rw [map_smul,Pi.smul_apply,Pi.smul_apply,Finsupp.smul_apply]
    exact Submodule.smul_mem _ _ h

end NativeDelay

#print axioms NativeDelay.uniform_cost
#print axioms NativeDelay.uniform_label
#print axioms NativeDelay.filtered_iff
