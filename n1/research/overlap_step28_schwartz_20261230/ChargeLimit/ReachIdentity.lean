import ChargeLimit.ReachAlgebra
import ChargeLimit.ReachSchur
import ChargeLimit.VertexMix

/-! Exact polarized identity with the collar derivative and both trace orderings. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.LocalResponse

open Chart (Near Index Bounds)
variable {N : ℕ+} {c : SU2 → ℝ} {n d : ℕ} {x y z : Index N} {p q r : ℝ}
open Haar (Edge straight)
open Chart (seed unit encode)
open FreeHessian (I idx inverse)
variable {D M K : ℝ}
open Force (Face faces visits)
open FreeHessian (touched stars active member readL firstTerm localH probe Bound ray)
variable {i j k : I N} {f : Face N} {X Y Z : Chart.Field N}
variable {a b : Coarse N}
open Chart (hessian action)
open Fluctuation (gaugeForm)

def extend (A : Tree.Links N) := encode (Forest.optimum N A)

lemma extend_add (A B : Tree.Links N) : extend (A+B) = extend A + extend B := by
  rw [extend,map_add]
  rfl

lemma diagonal_response (J : Force.Collar c) (A : Tree.Links N) :
    2 * gaugeForm c N A A =
      pair (extend A) (extend A) + Tree.shift J * hessian (action c 0) 0 (extend A) (extend A) := by
  have hd := (Fluctuation.diagonal J.valid A).1
  rw [Fluctuation.split_response J (Fluctuation.lifted_path A) (Tree.lifted A),
    Fluctuation.localShift,FreeHessian.reduction J.valid,diagonal] at hd
  have he := Chart.Bounds.flat J.valid (extend A)
  rw [Chart.diag,extend,Chart.links_encode,Forest.optimum_energy] at he
  unfold extend
  linarith only [hd,congrArg (fun r => Tree.shift J * r) he]

theorem identity (L : Bounds c) (J : Force.Collar c) (a b : Coarse N) :
    4 * gaugeForm c N (spike a) (spike b) = pair (lift a) (lift b) + pair (lift b) (lift a) +
      2 * Tree.shift J * hessian (action c 0) 0 (lift a) (lift b) := by
  have hu := diagonal_response J (spike a + spike b)
  simp only [map_add,add_apply,extend_add,pair_add] at hu
  rw [(Fluctuation.symmetric J.valid (spike b) (spike a)).1,
    L.symmetry L.zero_le L.origin (extend (spike b)) (extend (spike a))] at hu
  change 4 * gaugeForm c N (spike a) (spike b) =
    pair (extend (spike a)) (extend (spike b)) + pair (extend (spike b)) (extend (spike a)) +
      2 * Tree.shift J * hessian (action c 0) 0 (extend (spike a)) (extend (spike b))
  linarith only [hu,diagonal_response J (spike a),diagonal_response J (spike b)]

end ChargeLimit.LocalResponse
