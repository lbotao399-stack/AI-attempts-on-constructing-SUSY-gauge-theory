import ChargeLimit.ConditionalColor
import ChargeLimit.ConditionalMark
import ChargeLimit.LeafOptimal

/-! Integrated clover in the paper and physical normalization, tested against every real-linear reading. -/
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

open Whitney (Sites curl minimizing)
open Tree (field sample)
variable (L : ℂ →L[ℝ] ℝ) (x : Sites N) (i j : Fin 4) (a : Fin 3)

theorem strength (hc : IsCutoff c) (hP : Smooth P) (k : Tangent P A) :
    Responds (fun β t => average β c (fun U => L (Clover.strength U x i j a)) (P t))
      (L ((-1/2:ℂ)*Tree.field A x i j a)) := by
  apply average_response hc hP k (L.contDiff.comp (clover_smooth x i j a))
    (balanced_clover x i j a L)
  · intro U
    rw [Function.comp_apply,clover_eq]
  have h := L.hasFDerivAt.comp_hasDerivAt (0:ℝ) ((velocity k).clover x i j a)
  simp only [Tree.field,Forest.optimum_align A a] at h ⊢
  exact h

theorem physical (hc : IsCutoff c) (hP : Smooth P) (k : Tangent P A) :
    Responds (fun β t => average β c (fun U => L (Adapter.physical U x i j a)) (P t))
      (L (Tree.field A x i j a)) := by
  let B := L.comp (ContinuousLinearMap.mul ℝ ℂ (-2:ℂ))
  have h := strength B x i j a hc hP k
  have he : B ((-1/2:ℂ) * Tree.field A x i j a) = L (Tree.field A x i j a) := by
    change L ((-2:ℂ) * _) = _
    congr 1
    ring
  rw [he] at h
  exact h

end Model

end ChargeLimit.Thermal
