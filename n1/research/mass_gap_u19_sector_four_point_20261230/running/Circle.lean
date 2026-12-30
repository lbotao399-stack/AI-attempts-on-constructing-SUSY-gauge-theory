import SectorRunning.Disk

/-! Continuation of the angular Fourier–Laplace integral to complex angles. -/
noncomputable section
namespace SectorRunning
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology MeasureTheory GoT GoT.Theory LatticeGap
open scoped InnerProductSpace ComplexConjugate
variable {T : Theory} {D : Decomposition T}
open SectorFourth
open Complex
variable {r : ℝ}

def turn (m : ℝ) (z : ℂ) (x : Plane) : ℂ :=
  exp (m * cos z * x.1 + m * sin z * x.2)

def tangent (m : ℝ) (z : ℂ) (x : Plane) : ℂ :=
  turn m z x * (m * (-sin z) * x.1 + m * cos z * x.2)

theorem turn_derivative (m : ℝ) (z : ℂ) (x : Plane) :
    HasDerivAt (fun w => turn m w x) (tangent m z x) z :=
  ((((hasDerivAt_cos z).const_mul (m:ℂ)).mul_const x.1).add
    (((hasDerivAt_sin z).const_mul (m:ℂ)).mul_const x.2)).cexp

theorem Disk.entire (b : Disk r) (m : ℝ) :
    Differentiable ℂ (fun z : ℂ => transform b.μ (m * cos z) (m * sin z)) := by
  intro z
  have hc : Continuous (fun p : ℂ × Plane => tangent m p.1 p.2) := by
    unfold tangent turn
    fun_prop
  obtain ⟨C,hC⟩ := ((isCompact_closedBall z 1).prod
    (isCompact_closedBall (0:Plane) r)).exists_bound_of_continuousOn hc.continuousOn
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := b.μ) (x₀ := z) (F := turn m) (F' := tangent m) (ε := 1)
    (bound := fun _ => C) zero_lt_one
    (Eventually.of_forall fun w =>
      (show Continuous (turn m w) by unfold turn; fun_prop).aestronglyMeasurable)
    (b.int (by unfold turn; fun_prop))
    (show Continuous (tangent m z) by unfold tangent turn; fun_prop).aestronglyMeasurable
    (b.support.mono fun a ha w hw => hC (w,a) ⟨Metric.ball_subset_closedBall hw,ha⟩)
    (integrable_const _)
    (Eventually.of_forall fun x w _ => turn_derivative m w x)
  exact h.2.differentiableAt

theorem Disk.rotate (b : Disk r) (m : ℝ) (z : ℂ) :
    transform b.μ (m * cos z) (m * sin z) = transform b.μ m 0 := by
  have h₁ : AnalyticOnNhd ℂ (fun w : ℂ => transform b.μ (m * cos w) (m * sin w)) Set.univ :=
    fun w _ => (b.entire m).analyticAt w
  have h₂ : AnalyticOnNhd ℂ (fun _ : ℂ => transform b.μ m 0) Set.univ :=
    fun _ _ => analyticAt_const
  have ht : Tendsto ofReal (𝓝[>] (0:ℝ)) (𝓝[≠] (0:ℂ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,?_⟩
    · simpa using (continuous_ofReal.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ)))
    filter_upwards [self_mem_nhdsWithin] with a ha
    exact ofReal_ne_zero.mpr (ne_of_gt ha)
  exact congrFun (h₁.eq_of_frequently_eq h₂ (ht.frequently
    (Eventually.of_forall (b.rotation m)).frequently)) z

#print axioms SectorRunning.turn
#print axioms SectorRunning.tangent
#print axioms SectorRunning.turn_derivative
#print axioms SectorRunning.Disk.entire
#print axioms SectorRunning.Disk.rotate

end SectorRunning
end
