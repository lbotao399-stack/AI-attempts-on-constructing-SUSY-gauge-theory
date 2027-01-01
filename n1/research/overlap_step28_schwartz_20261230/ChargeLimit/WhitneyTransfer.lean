import ChargeLimit.WhitneyHessian
import ChargeLimit.WhitneyInvariant

/-! Commutation with the positive coarse Laplacian follows entirely
from the actual translation symmetry of the constrained problem. -/
noncomputable section
open Paper
namespace ChargeLimit.Whitney
variable {N : ℕ+} {i j k : Fin 4}

variable {b c : Bit} {x y : Lattice N}

variable {A B : Edges N} {a : Edges (N*2)} {F G : Faces N} {f g : Scalar N}

variable {Z : Faces (N*2)}

def stepLap (A : Edges N) (i : Fin 4) :=
  (A - slide A (unitStep i)) + (A - slide A (-unitStep i))

lemma edges_sum (A : Edges N) : lapEdges A = ∑ i, stepLap A i := by
  funext k x
  simp only [lapEdges,lap,Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [back,translate,diff,stepLap,Pi.add_apply,Pi.sub_apply,slide,neg_add_cancel_right]
  ring

lemma step_self (A B : Edges N) (i : Fin 4) :
    remainder (stepLap A i) B = remainder A (stepLap B i) := by
  rw [stepLap,stepLap,symmetric A (_+_),rem_add,rem_add,rem_sub,rem_sub,rem_sub,rem_sub,
    across A,opposite A,symmetric B A,symmetric (slide B _) A,symmetric (slide B _) A]
  ring

lemma sum_left (F : Fin 4 → Edges N) (B : Edges N) :
    remainder (∑ i, F i) B = ∑ i, remainder (F i) B := by
  change kernel N (∑ i, F i) B = ∑ i, kernel N (F i) B
  rw [map_sum,LinearMap.sum_apply]

theorem transfer (A B : Edges N) :
    remainder (lapEdges A) B = remainder A (lapEdges B) := by
  rw [edges_sum,edges_sum,symmetric A,sum_left,sum_left]
  exact Finset.sum_congr rfl fun i _ => (step_self A B i).trans (symmetric _ _)

end ChargeLimit.Whitney
