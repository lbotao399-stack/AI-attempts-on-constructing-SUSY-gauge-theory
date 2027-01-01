import VisibleFlow.Criteria
import LevelFlow.Level

/-! Only input weights through the requested cutoff enter the corrected layer. Higher eligible weights and the raw responses above the joint menu need no test. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix
open ReadingFit
namespace VisibleFlow

variable {V : ℕ → Type} [∀ n, AddCommGroup (V n)] [∀ n, Module ℂ (V n)]
variable {d : ℕ} {ι : Type} [Fintype ι]
    {Q : ∀ n, Module.End ℂ (V n)}

open LevelFlow

variable (S : Layer V d)

def visible (Q : ∀ n, Module.End ℂ (V n)) :=
  S.tests.spin = Q ∧ reflects S.tests S.incoming d

theorem old (a : S.aligned Q) : visible S Q := by
  refine ⟨a.1,reflects.original ?_⟩
  intro n p k
  exact a.2 _ p (k.trans S.fits)

def revision (h : visible S Q) : Layer V d where
  X := S.X
  tests := period S.tests
  incoming := corrected S.tests S.incoming
  eligible := d
  fits := le_rfl
  pivots := h.2.works.mp (fun k u => S.pivots k (u.trans_le S.fits))
  ratio := S.ratio
  ratio_ne := S.ratio_ne
  spacing := S.spacing
  spacing_ne := S.spacing_ne

theorem aligned (h : visible S Q) : (revision S h).aligned Q :=
  ⟨h.1,symmetry _ _ _⟩

theorem unchanged_matrix (h : visible S Q) (ι : Type) [Fintype ι] :
    (revision S h).matrix ι = S.matrix ι := by
  apply LinearEquiv.ext
  intro x
  exact LinearMap.congr_fun (h.2.agree.step S.ratio ι).symm x

theorem unchanged_columns (h : visible S Q) :
    Agree S.tests d d S.columns (revision S h).columns := by
  change Agree S.tests d d (S.tests.build S.incoming S.eligible)
    ((period S.tests).build (corrected S.tests S.incoming) d)
  rw [build_same]
  intro n p k
  rw [S.tests.coherent S.incoming k S.fits]
  exact (h.2.agree.build le_rfl) n p k

theorem matrix_spin (h : visible S Q) (x : Rows V ι d) :
    S.matrix ι (action Q ι d x) = action Q ι d (S.matrix ι x) := by
  rw [← unchanged_matrix S h]
  exact (aligned _ h).step x

end VisibleFlow

#print axioms VisibleFlow.old
#print axioms VisibleFlow.aligned
#print axioms VisibleFlow.unchanged_matrix
#print axioms VisibleFlow.unchanged_columns
#print axioms VisibleFlow.matrix_spin
