import ChargeLimit.IntegratedSign

/-! Difference bounds for the limits of the true finite-temperature susceptibilities. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Thermal

open Laplace (action prefactor mean partition heat rate Vanishes)
open TreeHaar (Free fill)
open Haar (law)
variable {N : ℕ+} {c : SU2 → ℝ} {s t β ε κ : ℝ}

namespace Model
open Tree (Tangent)
open Forest (optimum)
open Laplace (point Ambient)
open Haar (Edge)
variable {P : ℝ → GaugeField N} {A : Tree.Links N} {D : Tree.Links (N*2)}

open Whitney (Edges Scalar edgeNorm lapEdges curl centered lapFaces)
variable (hc : IsCutoff c)

def forceLimit (P : ℝ → GaugeField N) (a : Fin 3) : Edges N :=
  fun i x => limUnder atTop (fun β => _root_.deriv (source hc P x i a β) 0)

def strengthLimit (P : ℝ → GaugeField N) (a : Fin 3) (i j : Fin 4) : Scalar N :=
  fun x => limUnder atTop (fun β => _root_.deriv (fun t => average β c
    (fun U => (Adapter.physical U x i j a).re) (P t)) 0)

lemma force_limit (hP : Smooth P) (k : Tangent P A) (a : Fin 3) :
    forceLimit hc P a = (2:ℝ) • Tree.symmetricForce (A a) :=
  funext fun i => funext fun x => (literal x i a hc hP k).reversed.limUnder_eq

include hc in
lemma strength_limit (hP : Smooth P) (k : Tangent P A) (a : Fin 3) (i j : Fin 4) :
    (4:ℝ) • strengthLimit (c:=c) P a i j = Whitney.readClover (A a) i j := by
  funext x
  have he := (physical Complex.reCLM x i j a hc hP k).reversed.limUnder_eq
  simp only [Tree.field,Complex.reCLM_apply,Complex.ofReal_re] at he
  simp only [strengthLimit,Whitney.readClover,Pi.smul_apply,smul_eq_mul,he]

theorem estimates (hP : Smooth P) (k : Tangent P A) (a : Fin 3) (i j : Fin 4) :
    edgeNorm (forceLimit hc P a - (2:ℝ) • Tree.stencil (A a)) ≤
      1048640 * edgeNorm (lapEdges (lapEdges (A a))) ∧
    Whitney.size ((4:ℝ) • strengthLimit (c:=c) P a i j - centered (curl (A a)) i j) ≤
      2048 * Whitney.total (lapFaces (curl (A a))) := by
  rw [force_limit hc hP k,← smul_sub,Tree.edge_scale,abs_of_pos (by norm_num : (0:ℝ)<2),
    strength_limit hc hP k]
  exact ⟨by linarith only [Tree.table (A a)],Whitney.gain _ _ _⟩

end Model

end ChargeLimit.Thermal
