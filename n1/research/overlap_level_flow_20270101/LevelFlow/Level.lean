import LevelFlow.Scale

/-! One actual set of columns suffices at every smaller eligible order. The space of responses may change with the level. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix
open ReadingFit
namespace LevelFlow

structure Layer (V : ℕ → Type) [∀ n, AddCommGroup (V n)] [∀ n, Module ℂ (V n)] (d : ℕ) where
  X : Type
  [add : AddCommGroup X]
  [scalars : Module ℂ X]
  tests : Tests X V
  incoming : Family V X
  eligible : ℕ
  fits : d ≤ eligible
  pivots : tests.works incoming eligible
  ratio : ℂ
  ratio_ne : ratio ≠ 0
  spacing : ℂ
  spacing_ne : spacing ≠ 0

attribute [instance] Layer.add Layer.scalars

variable {V : ℕ → Type} [∀ n, AddCommGroup (V n)] [∀ n, Module ℂ (V n)]
variable {Q : ∀ n, Module.End ℂ (V n)}
variable {ι : Type} [Fintype ι] {d : ℕ}

def Layer.columns (S : Layer V d) : Family V S.X :=
  S.tests.build S.incoming S.eligible

def Layer.aligned (S : Layer V d) (Q : ∀ n, Module.End ℂ (V n)) :=
  S.tests.spin = Q ∧ S.tests.symmetry S.incoming S.eligible

def Layer.matrix (S : Layer V d) (ι : Type) [Fintype ι] : Rows V ι d ≃ₗ[ℂ] Rows V ι d :=
  down S.tests S.incoming S.pivots S.fits S.ratio_ne ι

theorem Layer.aligned.step {S : Layer V d} (e : S.aligned Q) (x : Rows V ι d) :
    S.matrix ι (action Q ι d x) = action Q ι d (S.matrix ι x) := by
  rw [← e.1]
  exact turn S.tests S.incoming S.pivots e.2 S.fits _ x

theorem Layer.aligned.inverse {S : Layer V d} (e : S.aligned Q) (x : Rows V ι d) :
    (S.matrix ι).symm (action Q ι d x) = action Q ι d ((S.matrix ι).symm x) := by
  rw [← e.1]
  exact forward_turn S.tests S.incoming S.pivots S.fits S.ratio_ne e.2 x

theorem Layer.filtration (S : Layer V d) {n : ℕ} (x : Rows V ι d) :
    Supported n (S.matrix ι x) ↔ Supported n x :=
  ⟨reflected _ _ S.pivots S.fits S.ratio_ne,fun p => filtered _ _ p _⟩

end LevelFlow

#print axioms LevelFlow.Layer.aligned.step
#print axioms LevelFlow.Layer.aligned.inverse
#print axioms LevelFlow.Layer.filtration
