import TargetReconstruction.ChargeDomain.Scale
import Mathlib.Analysis.Calculus.UniformLimitsDeriv

set_option linter.unusedSectionVars false
set_option maxHeartbeats 400000

namespace TargetReconstruction.Charge
open MeasureTheory Filter Complex Paper Cone
open scoped Topology ContDiff SchwartzMap InnerProductSpace ComplexConjugate FourierTransform
noncomputable section

variable {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V} {T : Theory V}
  {E : T.domain →ₗ[ℂ] T.domain}

/-- Convergent initial vectors give uniformly convergent translation orbits. -/
theorem uniform_orbit {x : ℕ → T.H} {y : T.H} (hx : Tendsto x atTop (𝓝 y)) :
    TendstoUniformly (fun n => orbit T (x n)) (orbit T y) atTop := by
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  filter_upwards [Metric.tendsto_nhds.mp hx ε hε] with n hn a
  rw [orbit, orbit, (T.poincare a 1).isometry.dist_eq, dist_comm]
  exact hn

/-- The orbit derivative formula passes to simultaneous limits of vectors and their energies. -/
theorem limit_deriv (L : T.H →L[ℂ] (Space →L[ℝ] T.H))
    (hL : ∀ (ψ : T.domain) (a : Space), HasFDerivAt (orbit T ψ) (L (orbit T (E ψ) a)) a)
    {x : ℕ → T.domain} {y z : T.H}
    (hx : Tendsto (fun n => (x n : T.H)) atTop (𝓝 y))
    (hz : Tendsto (fun n => (E (x n) : T.H)) atTop (𝓝 z)) (a : Space) :
    HasFDerivAt (orbit T y) (L (orbit T z a)) a := by
  exact hasFDerivAt_of_tendstoUniformly
    (L.uniformContinuous.comp_tendstoUniformly (uniform_orbit hz))
    (fun n b => hL (x n) b) (fun b => (uniform_orbit hx).tendsto_at b) a

/-- A sequence of orbits linked by the derivative formula consists of smooth orbits. -/
theorem smooth_chain (h : Wightman o T) (L : T.H →L[ℂ] (Space →L[ℝ] T.H))
    (y : ℕ → T.H)
    (hd : ∀ j a, HasFDerivAt (orbit T (y j)) (L (orbit T (y (j + 1)) a)) a) (j : ℕ) :
    ContDiff ℝ ∞ (orbit T (y j)) := by
  apply contDiff_infty.mpr
  intro n
  induction n generalizing j with
  | zero => exact contDiff_zero.mpr ((rep h).cont _)
  | succ n ih =>
    rw [Nat.cast_succ, contDiff_succ_iff_fderiv]
    refine ⟨fun a => (hd j a).differentiableAt, by simp, ?_⟩
    rw [show fderiv ℝ (orbit T (y j)) = (L.restrictScalars ℝ) ∘ orbit T (y (j + 1)) from
      funext fun a => (hd j a).fderiv]
    exact (L.restrictScalars ℝ).contDiff.comp (ih _)

/-- The orbit derivative formula computes momentum by evaluation at zero. -/
theorem momentum_formula (h : Wightman o T) (L : T.H →L[ℂ] (Space →L[ℝ] T.H))
    {x y : T.H} (hd : ∀ a, HasFDerivAt (orbit T x) (L (orbit T y a)) a) :
    T.momentum 3 x = -I • L y (unit 3) := by
  have ht := (hd 0).hasLineDerivAt (unit 3)
  have h0 : orbit T y 0 = y := (rep h).zero_apply y
  simp only [HasLineDerivAt, zero_add, h0] at ht
  exact congrArg (fun z : T.H => -I • z) ht.deriv

/-- The relation between a vector and its energy survives convergence of both. -/
theorem limit_energy (h : Wightman o T) (he : Energy E)
    (L : T.H →L[ℂ] (Space →L[ℝ] T.H))
    (hL : ∀ (ψ : T.domain) (a : Space), HasFDerivAt (orbit T ψ) (L (orbit T (E ψ) a)) a)
    {x : ℕ → T.domain} {y z : T.H}
    (hx : Tendsto (fun n => (x n : T.H)) atTop (𝓝 y))
    (hz : Tendsto (fun n => (E (x n) : T.H)) atTop (𝓝 z)) :
    y + T.momentum 3 y = z := by
  rw [momentum_formula h L (limit_deriv L hL hx hz)]
  have hc : Continuous (fun u => -I • L u (unit 3)) := by fun_prop
  apply tendsto_nhds_unique (hx.add ((hc.tendsto z).comp hz))
  exact hz.congr fun n => (he (x n)).trans
    (congrArg (fun v : T.H => (x n : T.H) + v) (momentum_formula h L (hL (x n))))

/-- The energy coordinates realize the smooth domain as a closed subspace of a countable product. -/
theorem closed_coords (h : Wightman o T) (r : Regular T) (he : Energy E) :
    IsClosed (Set.range fun ψ n => coord E n ψ) := by
  apply isSeqClosed_iff_isClosed.mp
  intro u y hu hy
  choose x hx using hu
  have ht (j : ℕ) : Tendsto (fun n => ((E ^ j) (x n) : T.H)) atTop (𝓝 (y j)) := by
    apply (tendsto_pi_nhds.mp hy j).congr
    exact fun n => (congrFun (hx n) j).symm
  have hs (j : ℕ) : Tendsto (fun n => (E ((E ^ j) (x n)) : T.H)) atTop (𝓝 (y (j + 1))) := by
    simpa only [pow_succ', Module.End.mul_apply] using ht (j + 1)
  obtain ⟨L, hL⟩ := derivative_factor h r he
  have hd (j : ℕ) := limit_deriv L hL (ht j) (hs j)
  let ψ : T.domain := ⟨y 0, (r.smooth _).mpr (smooth_chain h L y hd 0)⟩
  refine ⟨ψ, ?_⟩
  funext i
  change coord E i ψ = y i
  induction i with
  | zero => exact coord_zero E ψ
  | succ j ih =>
    change ((E ^ j) ψ : T.H) = y j at ih
    rw [coord_succ, he _, ih]
    exact limit_energy h he L hL (ht j) (hs j)

end
end TargetReconstruction.Charge
