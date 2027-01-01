import NativeBound.Prices

/-! A finite menu of separate endpoint estimates suffices. There is no uniform hypothesis in the degree. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix
open ReadingFit
open LatticeGap (Raw Label)
open LatticeCharacter LevelFlow
open LatticeGap (Trajectory Renormalization)
open LatticeDag.OneMap OrderedIndex
open NativeFlow
namespace NativeBound

variable {tr : Trajectory} {s N r q t d i : ℕ} {w : Width}
variable {f g : ℕ → ℝ}

theorem Subpower.add (a : Subpower tr f) (b : Subpower tr g) :
    Subpower tr (fun n => f n + g n) := by
  refine ⟨fun n => add_nonneg (a.nonneg n) (b.nonneg n),fun ε h => ?_⟩
  obtain ⟨C,c,u⟩ := a.bound _ h
  obtain ⟨D,d,v⟩ := b.bound _ h
  refine ⟨C+D,add_nonneg c d,fun n => ?_⟩
  rw [add_mul]
  exact add_le_add (u n) (v n)

theorem subtotal {ι : Type} {b : ι → ℕ → ℝ} (h : ∀ j, Subpower tr (b j)) (I : Finset ι) :
    Subpower tr (fun n => ∑ j ∈ I, b j n) := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa using constant tr (show (0:ℝ) ≤ 0 from le_rfl)
  | @insert i I hi ih => simpa only [Finset.sum_insert hi] using (h i).add ih

theorem menu {ι : Type} [Fintype ι] {p : ι → ℕ → ℝ}
    (h : ∀ j, Subpower tr (p j)) :
    ∃ b, Subpower tr b ∧ ∀ j n, p j n ≤ b n :=
  ⟨_,subtotal h Finset.univ,fun j n =>
    Finset.single_le_sum (f := fun i => p i n) (fun i _ => (h i).nonneg n)
      (Finset.mem_univ j)⟩

end NativeBound

#print axioms NativeBound.Subpower.add
#print axioms NativeBound.subtotal
#print axioms NativeBound.menu
