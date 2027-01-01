import NativeBound.Stencil
import NativeBound.Tests

/-! Use fixed terminal templates only on basis elements of positive allowed weights. -/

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

open LatticeGap (Factor wordWeight)
open LatticeDag.Symmetry (coeffL)
variable {tr : Trajectory} {s N r q t d i : ℕ} {w : Width}
variable {A : Design tr}
variable {x : ℝ} {h : ℕ → ℝ}

def Templates (A : Design tr) (x : ℝ) (h : ℕ → ℝ) (d : ℕ) :=
  ∀ n, 0 < n → n ≤ d → ∀ k : Slot n,
    Nonempty (Expansion tr x h n (E := A.live d)
      fun i N u => (A.run d i N u).terminal n (basis n k))

theorem Templates.prices (a : Templates A x h d) (m : Antitone tr.a)
    (p : 1 < x) (b : ∀ k, 1 ≤ h k) (l : List Factor)
    (n : ℕ) (e : 0 < n) (f : n ≤ d) (k : Slot n) :
    Control tr (E := A.live d) fun i N u =>
      ‖coeffL l ((A.run d i N u).terminal n (basis n k))‖ := by
  obtain ⟨L⟩ := a n e f k
  exact L.cost m p b l

theorem Templates.dimension (a : Templates A x h d) (u : A.live d i N) :
    degreeTest (A.run d i N u).terminal d := by
  intro n p b v
  rw [← (basis n).sum_equivFun v,map_sum]
  apply Submodule.sum_mem
  intro k _
  obtain ⟨L⟩ := a n p b k
  rw [map_smul]
  exact Submodule.smul_mem _ _ (L.degree u)

theorem Templates.grading (a : Templates A x h d) (u : A.live d i N) :
    levelWords (A.run d i N u).terminal d := by
  intro n p b v
  rw [← (basis n).sum_equivFun v,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro k _
  obtain ⟨L⟩ := a n p b k
  rw [map_smul,map_smul]
  exact congrArg (fun z : Raw => (basis n).equivFun v k • z) (L.pure u)

end NativeBound

#print axioms NativeBound.Templates.prices
#print axioms NativeBound.Templates.dimension
#print axioms NativeBound.Templates.grading
