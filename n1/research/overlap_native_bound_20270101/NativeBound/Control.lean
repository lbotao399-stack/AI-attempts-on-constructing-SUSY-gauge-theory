import NativeBound.Sums

/-! Bounds use a single nonnegative envelope in N, simultaneously on every active period. No choice of a cutoff for each period. -/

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

def Control (tr : Trajectory) {E : ℕ → ℕ → Prop} (f : ∀ i N, E i N → ℝ) : Prop :=
  ∃ b, Subpower tr b ∧ ∀ i N (u : E i N), f i N u ≤ b N

variable {tr : Trajectory} {E : ℕ → ℕ → Prop}
variable {f g : ∀ i N, E i N → ℝ}

theorem Control.fixed (tr : Trajectory) {a : ℝ} (h : 0 ≤ a) :
    Control tr (E := E) (fun _ _ _ => a) :=
  ⟨_,constant tr h,fun _ _ _ => le_rfl⟩

theorem Control.add (u : Control tr f) (v : Control tr g) :
    Control tr (E := E) (fun i N e => f i N e + g i N e) := by
  obtain ⟨_,a,x⟩ := u
  obtain ⟨_,b,y⟩ := v
  exact ⟨_,a.add b,fun i N e => add_le_add (x i N e) (y i N e)⟩

theorem Control.mul (u : Control tr f) (v : Control tr g) (h : ∀ i N e, 0 ≤ g i N e) :
    Control tr (E := E) (fun i N e => f i N e * g i N e) := by
  obtain ⟨_,a,x⟩ := u
  obtain ⟨_,b,y⟩ := v
  exact ⟨_,a.mul b,fun i N e => mul_le_mul (x i N e) (y i N e) (h i N e) (a.nonneg N)⟩

theorem Control.pow (u : Control tr f) (h : ∀ i N e, 0 ≤ f i N e) (k : ℕ) :
    Control tr (E := E) (fun i N e => f i N e ^ k) := by
  obtain ⟨_,a,x⟩ := u
  exact ⟨_,a.power k,fun i N e => pow_le_pow_left₀ (h i N e) (x i N e) k⟩

theorem Control.down (u : Control tr f) (h : ∀ i N e, g i N e ≤ f i N e) :
    Control tr g := by
  obtain ⟨_,a,x⟩ := u
  exact ⟨_,a,fun i N e => (h i N e).trans (x i N e)⟩

theorem together {ι : Type} [Fintype ι] (F : ι → ∀ i N, E i N → ℝ)
    (h : ∀ j, Control tr (F j)) :
    Control tr (E := E) (fun i N e => ∑ j, F j i N e) := by
  choose b hb hq using h
  exact ⟨_,subtotal hb Finset.univ,fun i N e => Finset.sum_le_sum fun j _ => hq j i N e⟩

end NativeBound

#print axioms NativeBound.Control.fixed
#print axioms NativeBound.Control.add
#print axioms NativeBound.Control.mul
#print axioms NativeBound.Control.pow
#print axioms NativeBound.Control.down
#print axioms NativeBound.together
