import ChargeLimit.IntegratedRows

/-! At every fixed regulator the integrated derivative matches the same fitted coefficients used by the signed comparison. -/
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

def fittedRow (G : ℕ → Cube.Normalizer) (b : Mixing.Runs) (n : ℕ)
    (A : Tree.Links N) (x : Lattice N) (α : Fin 4) :=
  Mixing.scale G b α n •
    (Adapter.spin ((4:ℂ) • Tree.field A x) (Center.operator 1) x α -
      (b (Cube.side α) n).q • gauge A x α)

lemma fitted_eq (G : ℕ → Cube.Normalizer) (b : Mixing.Runs) (n : ℕ)
    (A : Tree.Links N) (x : Lattice N) (α : Fin 4) :
    symbol (Push.linkFactor G b α n) (Push.spinFactor G b α n) A x α =
      fittedRow G b n A x α := by
  rw [symbol,fittedRow,Push.linkFactor,Push.spinFactor,Adapter.spin_scale,smul_sub,
    smul_smul,smul_smul,add_comm,sub_eq_add_neg,← neg_smul]
  congr 2 <;> ring

theorem fitted (hc : IsCutoff c) (hP : Smooth P) (k : Tangent P A)
    (G : ℕ → Cube.Normalizer) (b : Mixing.Runs) (n : ℕ)
    (x : Lattice N) (α : Fin 4) (φ : Grassmann N →ₗ[ℂ] ℂ) :
    Reads c P (fun β U => φ (Tree.response β hc (Push.linkFactor G b α n)
      (Push.spinFactor G b α n) x α U)) (φ (fittedRow G b n A x α)) := by
  rw [← fitted_eq]
  exact equations x α φ hc hP k _ _

end Model

end ChargeLimit.Thermal
