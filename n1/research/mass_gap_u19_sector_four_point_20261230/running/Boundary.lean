import SectorRunning.Timelike

/-! The uniform transform bounds include zero frequency and the lightlike boundary. -/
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

theorem Disk.continuous (b : Disk r) (p : ℝ) :
    Continuous fun t : ℝ => transform b.μ t (p * I) := by
  let F := fun (t : ℝ) (x : Plane) => exp (t * (x.1 : ℂ) + p * I * x.2)
  have hc : Continuous (fun a : ℝ × Plane => F a.1 a.2) := by unfold F; fun_prop
  refine continuous_iff_continuousAt.mpr fun s => ?_
  obtain ⟨C,hC⟩ := ((isCompact_closedBall s 1).prod
    (isCompact_closedBall (0:Plane) r)).exists_bound_of_continuousOn hc.continuousOn
  refine continuousAt_of_dominated (F := F) (bound := fun _ => C)
    (Eventually.of_forall fun t => (show Continuous (F t) by unfold F; fun_prop).aestronglyMeasurable)
    ?_ (integrable_const _) (Eventually.of_forall fun x => by unfold F; fun_prop)
  filter_upwards [Metric.closedBall_mem_nhds s zero_lt_one] with t ht
  exact b.support.mono fun x hx => hC (t,x) ⟨ht,hx⟩

theorem Disk.cone (b : Disk r) (hr : 0 ≤ r) {E p : ℝ} (hp : 0 ≤ p) (he : p ≤ E) :
    1 ≤ ‖transform b.μ E (p * I)‖ ∧ ‖transform b.μ E (p * I)‖ ≤ Real.exp (r * E) := by
  have lim := ((b.continuous p).norm.tendsto E).mono_left
    (nhdsWithin_le_nhds (s := Set.Ioi E))
  have ev : ∀ᶠ t : ℝ in 𝓝[>] E, 1 ≤ ‖transform b.μ t (p * I)‖ ∧
      ‖transform b.μ t (p * I)‖ ≤ Real.exp (r * t) := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    obtain ⟨m,hm,hl,h⟩ := b.timelike hp (lt_of_le_of_lt he ht)
    rw [h]
    exact ⟨(b.axis m hm).1,(b.axis m hm).2.trans
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hl hr))⟩
  refine ⟨ge_of_tendsto lim (ev.mono fun _ h => h.1),?_⟩
  have hb := ((show Continuous (fun t : ℝ => Real.exp (r * t)) by fun_prop).tendsto E)
  exact le_of_tendsto_of_tendsto lim (hb.mono_left nhdsWithin_le_nhds) (ev.mono fun _ h => h.2)

#print axioms SectorRunning.Disk.continuous
#print axioms SectorRunning.Disk.cone

end SectorRunning
end
