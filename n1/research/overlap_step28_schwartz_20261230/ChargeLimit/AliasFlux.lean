import ChargeLimit.AliasFrame

/-! Discrete integration by parts for a transverse field in one link direction. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.AxialSchur

open Whitney (Sites Scalar Edges Bit root node lo hi hi_ne lo_ne hi_self lo_self
  mass dot diff back lap curl wilson down energy schur)
variable {N : ℕ+} {i j k l d : Fin 4} {x y : Sites N} {b : Bit}
variable {f g : Scalar N} {t s u r : ℝ}
variable {A B : Edges N} {V : Edges (N*2)}

def edge (i : Fin 4) (f : Scalar N) : Edges N := fun j => if j = i then f else 0

def flux (A B : Edges N) := ∑ a, ∑ b, dot (diff a (A b)) (curl B a b)

lemma flux_pair (A B : Edges N) : wilson A B = 2 * flux A B := by
  let u (a b : Fin 4) := dot (diff a (A b)) (curl B a b)
  have he (a b : Fin 4) : dot (curl A a b) (curl B a b) = u a b + u b a := by
    unfold u
    rw [Whitney.skew B a b]
    simp only [dot,← Finset.sum_add_distrib,Pi.neg_apply]
    exact Finset.sum_congr rfl fun x _ => by rw [Whitney.delta]; unfold diff; ring
  rw [Whitney.wilson,Whitney.pairFaces]
  simp only [he,Finset.sum_add_distrib]
  change (∑ a, ∑ b, u a b) + (∑ a, ∑ b, u b a) = 2 * ∑ a, ∑ b, u a b
  rw [Finset.sum_comm (f:=fun a b => u b a),two_mul]

lemma edge_flux (i : Fin 4) (f : Scalar N) (A : Edges N) :
    flux (edge i f) A = ∑ a, dot (diff a f) (curl A a i) := by
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_eq_single i]
  · simp [edge]
  · intro b _ hb
    simp [edge,hb,diff,dot]
  · simp

lemma shift_zero (h : ∀ x, f (x+unitStep i) = f x) (a : Fin 4) :
    Whitney.back i (diff a f) = 0 := by
  funext x
  have he (y : Sites N) : f (y-unitStep i) = f y :=
    (h _).symm.trans (congrArg f (sub_add_cancel _ _))
  simp only [Whitney.back,Whitney.translate,Pi.sub_apply,diff,Pi.zero_apply,← sub_eq_add_neg]
  rw [show x - unitStep i + unitStep a = x + unitStep a - unitStep i by abel,he,he,sub_self]

end ChargeLimit.AxialSchur
