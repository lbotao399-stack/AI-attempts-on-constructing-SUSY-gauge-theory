import ChargeLimit.GDTrace

/-! Mixed derivative of the finite matrix determinant for the prescribed Fourier jet. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.VectorLoop.FiniteDet

open Matrix
open Annulus (axis)
variable {I K : Type} [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K]
variable {σ : Equiv.Perm K} {X Y Z P T : K → Mat I I}
  {x y a b : ℝ}
variable {J : Jet I I} {F : Symbol I} {p : K → Space}
  {u v w : Space} {r h s l : ℝ} {i j : Fin 4}

def action (J : Jet I I) (p : K → Space) (σ : Equiv.Perm K) (r h : ℝ) (w : Space) :=
  response σ (fun k => J.base r h (p k))
    (fun k => J.hop r h (p k + w) (-w)) (fun k => J.hop r h (p k) w)
    (fun k => J.both r h (p k) w)

theorem routed (h₀ : ∀ k, J.base r h (p k) * F r h (p k) = 1)
    (h₁ : ∀ k, F r h (p (σ k)) = F r h (p k + w)) :
    Mixed (action J p σ r h w) (∑ k, (price J F r h (p k) w).re) := by
  have he := loop σ (fun k => _root_.mul_eq_one_comm.mp (h₀ k))
    (fun k => J.hop r h (p k + w) (-w)) (fun k => J.hop r h (p k) w)
    (fun k => J.both r h (p k) w)
  simp only [h₁] at he
  exact he

end ChargeLimit.VectorLoop.FiniteDet
