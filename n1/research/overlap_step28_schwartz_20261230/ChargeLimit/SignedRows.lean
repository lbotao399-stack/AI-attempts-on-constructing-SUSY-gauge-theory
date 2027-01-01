import ChargeLimit.SignedMoving
import ChargeLimit.IntegratedFitted

/-! Signed conditional responses with the full coarse Gaussian and any weakly continuous external Grassmann insertion. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Thermal

open Laplace (action prefactor mean partition heat rate Vanishes)
open TreeHaar (Free fill)
open Haar (law)
variable {N : ℕ+} {c : SU2 → ℝ} {s t β ε κ : ℝ}

namespace Signed
open Equation (Mark)
open Model (Smooth averageC)
open Tree (Tangent)
variable {P : ℝ → GaugeField N} {A : Tree.Links N} {V : GaugeField N}

variable {B : GaugeField N → Grassmann N}

theorem equations (hc : IsCutoff c) (hP : Smooth P) (k : Tangent P A)
    (hb : Weak (fun t => B (P t))) (v w : ℂ) (x : Lattice N) (α : Fin 4) :
    CResponds (fun β t => ratio β hc (Tree.response β hc v w x α) (B (P t)) (P t))
      (test 1 (B 1) (Model.symbol v w A x α)) :=
  transfer (B:=B) (Y:=fun β => Tree.response β hc v w x α) hc k hb
    (fun _ hp => tame hc hp.ne' v w x α) (fun _ _ => TreeHaar.response hc v w x α)
    (fun φ => Model.equations x α φ hc hP k v w)

theorem fitted (hc : IsCutoff c) (hP : Smooth P) (k : Tangent P A)
    (hb : Weak (fun t => B (P t))) (G : ℕ → Cube.Normalizer) (b : Mixing.Runs) (n : ℕ)
    (x : Lattice N) (α : Fin 4) :
    CResponds (fun β t => ratio β hc (Tree.response β hc (Push.linkFactor G b α n)
      (Push.spinFactor G b α n) x α) (B (P t)) (P t))
      (test 1 (B 1) (Model.fittedRow G b n A x α)) := by
  rw [← Model.fitted_eq]
  exact equations (B:=B) hc hP k hb _ _ x α

end Signed

end ChargeLimit.Thermal
