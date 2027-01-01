import NativeDelay.Uniform
import NativeBound.Readings
import NativeBound.Powers

/-! Tests of original noncommutative words in derivative lists, on the genuine homogeneous basis. Colours and word order are retained. -/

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

open LatticeGap (Factor Letter wordWeight)
open LatticeDag.Symmetry (coeffL)
open WeightTurn

abbrev Jet := List (Fin 4)
abbrev Word := List Factor
abbrev Query (d : ℕ) := Slot d × Jet × Word

theorem letters : Countable Letter := by
  let code : Letter → (Jet × Fin 4) ⊕ (Jet × Fin 4 × Fin 4)
    | .curv γ μ ν => .inr (γ,μ,ν)
    | .gluino γ μ => .inl (γ,μ)
  apply Injective.countable (f := code)
  intro v w a
  cases v <;> cases w <;> simp_all only [code,Sum.inl.injEq,Sum.inr.injEq,Prod.mk.injEq,
    Letter.curv.injEq,Letter.gluino.injEq,reduceCtorEq]

theorem queries (d : ℕ) : Countable (Query d) := by
  letI := letters
  unfold Query Word Jet
  infer_instance

def exponent (d : ℕ) (γ : Jet) (l : Word) : ℝ :=
  -(((d:ℝ) - 2 * γ.length - wordWeight l) / 2)

theorem budget_eq (d : ℕ) (γ : Jet) (l : Word) (ε : ℝ) :
    exponent d γ l - ε = canonical d γ.length (wordWeight l) ε := by
  unfold exponent canonical
  ring

def cost (d : ℕ) (z : Query d) := exponent d z.2.1 z.2.2

def monitor (J : Columns) (d : ℕ) (i N : ℕ) (γ : Jet) (l : Word) :
    LevelFlow.Field d →ₗ[ℂ] ℂ where
  toFun := fun v => coeffL l (J d (takeLabel d v) i N γ)
  map_add' := by
    intro x y
    rw [map_add,map_add,Pi.add_apply,Pi.add_apply,Finsupp.add_apply,map_add]
  map_smul' := by
    intro c v
    rw [map_smul,map_smul,Pi.smul_apply,Pi.smul_apply,Finsupp.smul_apply,map_smul]
    rfl

def reading (J : Columns) (d : ℕ) (z : Query d) (i N : ℕ) : ℝ :=
  ‖coeffL z.2.2 (J d (roster d z.1) i N z.2.1)‖

theorem measured (J : Columns) (d i N : ℕ) (k : Slot d) (γ : Jet) (l : Word) :
    ‖monitor J d i N γ l (basis d k)‖ = reading J d (k,γ,l) i N := rfl

end NativeDelay

#print axioms NativeDelay.letters
#print axioms NativeDelay.queries
#print axioms NativeDelay.budget_eq
#print axioms NativeDelay.measured
