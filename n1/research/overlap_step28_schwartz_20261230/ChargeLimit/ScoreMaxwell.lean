import ChargeLimit.ScoreNeedle
import ChargeLimit.WhitneyForce

/-! Identify the Maxwell force sign by periodic summation by parts, independently of the logarithmic calculation. -/
noncomputable section
open Paper Matrix Filter
open scoped Matrix.Norms.L2Operator Topology
namespace ChargeLimit.Tree
variable {N : ℕ+} {i j k : Fin 4} {x : Lattice N} {a b : Fin 3}

open Whitney (Sites Edges Faces curl down diff)
variable {U V : ℝ → GaugeField N} {A B : Links N} {u : ℝ → GaugeField (N*2)} {D : Links (N*2)}

open Equation (Edge spot)
variable {p : Force.Face N} {e : Edge N} {r : Bool}

open Whitney (dot duality wilson back)

def maxwell (A : Edges N) (e : Edge N) : ℝ :=
  ∑ i, (curl A i e.2 e.1 - curl A i e.2 (e.1-unitStep i))

lemma halves (A B : Edges N) :
    wilson A B = 2 * ∑ i, ∑ j, dot (curl A i j) (diff i (B j)) := by
  have he (i j : Fin 4) : dot (curl A i j) (curl B i j) =
      dot (curl A i j) (diff i (B j)) + dot (curl A j i) (diff j (B i)) := by
    rw [Whitney.skew A i j,show curl B i j = diff i (B j) - diff j (B i) from rfl,
      Whitney.dot_sub]
    simp [dot,sub_eq_add_neg]
  simp only [Whitney.wilson,Whitney.pairFaces,he,Finset.sum_add_distrib]
  rw [two_mul]
  congr 1
  exact Finset.sum_comm

lemma pin (f : Whitney.Scalar N) (e : Edge N) (j : Fin 4) :
    dot (needle e j) f = if j = e.2 then f e.1 else 0 := by
  obtain ⟨y,k⟩ := e
  by_cases h : j = k <;> simp [dot,needle,h]

theorem divergence (A : Edges N) (e : Edge N) :
    wilson A (needle e) = -2 * maxwell A e := by
  have he (i j : Fin 4) : dot (curl A i j) (diff i (needle e j)) =
      if j = e.2 then back i (curl A i j) e.1 else 0 := by
    rw [Whitney.dot_flip,← duality,pin]
  rw [halves,maxwell,neg_mul,← mul_neg]
  simp only [he,Finset.sum_ite_eq',Finset.mem_univ,↓reduceIte,
    Whitney.back,Pi.sub_apply,Whitney.translate,← Finset.sum_neg_distrib,neg_sub]
  simp only [sub_eq_add_neg]

end ChargeLimit.Tree
