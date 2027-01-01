import ChargeLimit.TreeTrace
import ChargeLimit.TreePlanes
import ChargeLimit.TreeFiber
import ChargeLimit.ForceEnvelope

/-! The normalized small-field coefficient of S_W on a general based path of fine link matrices. -/
noncomputable section
open Paper Matrix Filter
open scoped Matrix.Norms.L2Operator Topology
namespace ChargeLimit.Tree
variable {N : ℕ+} {i j k : Fin 4} {x : Lattice N} {a b : Fin 3}

open Whitney (Sites Edges Faces curl down diff)
variable {U V : ℝ → GaugeField N} {A B : Links N} {u : ℝ → GaugeField (N*2)} {D : Links (N*2)}

def wilson (U : GaugeField (N*2)) := 4 * Force.action U

def HasCost (u : ℝ → GaugeField (N*2)) (r : ℝ) :=
  Tendsto (fun t => wilson (u t) / t^2) (𝓝[≠] 0) (𝓝 r)

lemma Tangent.loop (h : Tangent u D) (p : Force.Face N) :
    Path (fun t => Force.loop p (u t)) (flux D p) :=
  h.plaquette _ _ _

theorem Tangent.cost (h : Tangent u D) : HasCost u (kinetic D / 4) := by
  have he := (tendsto_finsetSum (Force.faces N) (fun p _ => face (h.loop p))).const_mul 4
  rw [← Finset.sum_div,show 4 * ((∑ p ∈ Force.faces N, lengthSq (flux D p)) / 8) =
    kinetic D / 4 by rw [← total]; ring] at he
  apply he.congr'
  refine Eventually.of_forall fun t => ?_
  simp only [wilson,Force.action,← Finset.sum_div,mul_div_assoc]

lemma cost_unique {r s : ℝ} (h : HasCost u r) (k : HasCost u s) : r = s :=
  tendsto_nhds_unique h k

end ChargeLimit.Tree
