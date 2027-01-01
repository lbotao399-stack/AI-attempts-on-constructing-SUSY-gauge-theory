import ChargeLimit.ScoreDual

/-! Symmetric root averaging is an ℓ² contraction and preserves the uniform fourth-difference bound. -/
noncomputable section
open Paper Matrix Filter
open scoped Matrix.Norms.L2Operator Topology
namespace ChargeLimit.Tree
variable {N : ℕ+} {i j k : Fin 4} {x : Lattice N} {a b : Fin 3}

open Whitney (Sites Edges Faces curl down diff)
variable {U V : ℝ → GaugeField N} {A B : Links N} {u : ℝ → GaugeField (N*2)} {D : Links (N*2)}

open Equation (Edge spot)
variable {p : Force.Face N} {e : Edge N} {r : Bool}

open Whitney (lapEdges edgeNorm)

def average (B : Edges N) : Edges N := fun i x =>
  (B i x + B i (x-unitStep i))/2

lemma contraction (B : Edges N) : edgeNorm (average B) ≤ edgeNorm B := by
  apply Real.sqrt_le_sqrt
  refine Finset.sum_le_sum fun i _ => ?_
  have he (x : Sites N) : (average B i x)^2 ≤ ((B i x)^2 + (B i (x + -unitStep i))^2) / 2 := by
    simp only [average,sub_eq_add_neg]
    nlinarith only [sq_nonneg (B i x - B i (x + -unitStep i))]
  refine (Finset.sum_le_sum (s:=Finset.univ) (fun x _ => he x)).trans_eq ?_
  rw [← Finset.sum_div,Finset.sum_add_distrib,
    Whitney.shift (fun x => (B i x)^2) (-unitStep i),add_self_div_two]
  rfl

def symmetricForce (A : Edges N) : Edges N := average (fun i x => inducedForce A (x,i))
def stencil (A : Edges N) : Edges N := average (fun i x => maxwell A (x,i))

theorem table (A : Edges N) :
    edgeNorm (symmetricForce A - stencil A) ≤ 524320 * edgeNorm (lapEdges (lapEdges A)) := by
  have he : symmetricForce A - stencil A = average (difference A) := by
    funext i x
    simp only [symmetricForce,stencil,Pi.sub_apply,average,difference]
    ring
  rw [he]
  exact (contraction _).trans (all_links A)

lemma edge_scale (c : ℝ) (A : Edges N) :
    edgeNorm (c • A) = |c| * edgeNorm A := by
  have he : Whitney.edgeMass (c • A) = c^2 * Whitney.edgeMass A := by
    simp only [Whitney.edgeMass,Whitney.mass,Pi.smul_apply,smul_eq_mul,mul_pow,Finset.mul_sum]
  rw [edgeNorm,he,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq_eq_abs]
  rfl

end ChargeLimit.Tree
