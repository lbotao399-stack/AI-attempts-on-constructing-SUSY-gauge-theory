import NativeDelay.Basis

/-! The width, starting level, placement and local matrices may be different in each fixed period. Only the actual trajectory and homogeneous basis are common. -/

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

open WeightTurn

abbrev Panels (tr : Trajectory) := ℕ → ℕ → Design tr

variable {tr : Trajectory}

def single (A : Design tr) (i m : ℕ) : Design tr :=
  { A with
    live := fun d j N => A.live d j N ∧ j = i ∧ m ≤ N
    run := fun d j N u => A.run d j N u.1 }

def cells (P : Panels tr) : Region := fun d i N => (P d i).live d i N

def actual (P : Panels tr) : Columns := fun d =>
  { toFun := fun v i N => (P d i).rows d v i N
    map_add' := by
      intro v w
      funext i N
      rw [map_add]
      rfl
    map_smul' := by
      intro c v
      funext i N
      rw [map_smul]
      rfl }

variable {P : Panels tr} {d i N m : ℕ}

theorem same_row (v : Label) (u : cells P d i N) (a : m ≤ N) :
    (single (P d i) i m).rows d v i N = actual P d v i N := by
  rw [(single (P d i) i m).on (d := d) (i := i) (N := N) ⟨u,rfl,a⟩ v]
  exact ((P d i).on u v).symm

def Checked (P : Panels tr) :=
  ∀ d, ∀ᶠ i in atTop, ∃ m, InputsAt (single (P d i) i m) d

theorem panel (e : InputsAt (single (P d i) i m) d) :
    FixedPeriod tr (cells P) (actual P) d i := by
  constructor
  · filter_upwards [eventually_ge_atTop m] with N h
    intro u v _ γ
    change (P d i).rows d v i N γ ∈ _
    rw [(P d i).on u]
    exact ((P d i).run d i N u).weighted.filtration (e.degree i N ⟨u,rfl,h⟩) _ _
  apply Fine.of_bound
  rintro ⟨k,γ,l⟩ ε p
  obtain ⟨C,_,c⟩ := e.power (roster_pure d k) γ l p
  refine ⟨C,?_⟩
  filter_upwards [eventually_ge_atTop m] with N h
  intro u
  change ‖LatticeDag.Symmetry.coeffL l (actual P d (roster d k) i N γ)‖ ≤
    C * tr.a N ^ (exponent d γ l - ε)
  rw [← same_row _ u h,budget_eq]
  exact c i N ⟨u,rfl,h⟩

theorem Checked.prices (a : Checked P) : LocalPrices tr (cells P) (actual P) := by
  intro m
  filter_upwards [a m] with i h
  obtain ⟨_,k⟩ := h
  exact panel k

end NativeDelay

#print axioms NativeDelay.same_row
#print axioms NativeDelay.panel
#print axioms NativeDelay.Checked.prices
