import VisibleFlow.Supply

/-! The profile radius acts on independent positions before equal derivative lists are joined. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix
open ReadingFit
open LatticeGap (Raw Label)
open LatticeCharacter LevelFlow
open LatticeGap (Trajectory Renormalization)
open LatticeDag.OneMap OrderedIndex
open VisibleFlow
namespace NativeFlow

variable {V : ℕ → Type} [∀ n, AddCommGroup (V n)] [∀ n, Module ℂ (V n)]
variable {ι : Type} [Fintype ι] {d : ℕ}

def scale (r : ℂ) (ι : Type) [Fintype ι] (d : ℕ) : Module.End ℂ (Rows V ι d) :=
  units (fun _ => 1) r ι d

theorem component (r : ℂ) (x : Rows V ι d) (i : Index ι d) :
    scale r ι d x i = r ^ order (jet i) • x i := by
  rw [scale,units_at,one_mul]

theorem product (a b : ℂ) (x : Rows V ι d) :
    scale a ι d (scale b ι d x) = scale (a*b) ι d x := by
  funext i
  rw [component,component,component,smul_smul,mul_pow]

theorem scalar_one (x : Rows V ι d) : scale 1 ι d x = x := by
  funext i
  rw [component,one_pow,one_smul]

theorem rotate (r : ℂ) (Q : ∀ n, Module.End ℂ (V n)) (x : Rows V ι d) :
    scale r ι d (action Q ι d x) = action Q ι d (scale r ι d x) := by
  funext i
  change scale r ι d _ i = Q (field i) (scale r ι d x i)
  rw [component,component,map_smul]
  rfl

theorem filtration {n : ℕ} (r : ℂ) {x : Rows V ι d} (h : Supported n x) :
    Supported n (scale r ι d x) := by
  intro i e
  rw [component,h i e,smul_zero]

end NativeFlow

#print axioms NativeFlow.component
#print axioms NativeFlow.product
#print axioms NativeFlow.scalar_one
#print axioms NativeFlow.rotate
#print axioms NativeFlow.filtration
