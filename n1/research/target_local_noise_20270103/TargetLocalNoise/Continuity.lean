import TargetLocalNoise.Exchange

/-! Continuity at the top derivative uses dominated convergence of the sixth derivative itself. -/

namespace TargetLocalNoise
noncomputable section
open Filter Topology MeasureTheory
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
variable {U : Set E} {F : Ω → E → Y} {b : Ω → ℝ}
theorem jet_continuous {f : E → Y} (ho : IsOpen U)
    (hf : ∀ x ∈ U, ContDiffAt ℝ 6 f x) {k : ℕ} (hk : k ≤ 6)
    {x : E} (hx : x ∈ U) : ContinuousAt (iteratedFDeriv ℝ k f) x := by
  have c : ContDiffOn ℝ 6 f U := fun z hz => (hf z hz).contDiffWithinAt
  have a := ((contDiffOn_nat_iff_continuousOn_differentiableOn (n:=6) ho.uniqueDiffOn).mp
    c).1 k hk
  have e : Set.EqOn (iteratedFDeriv ℝ k f) (iteratedFDerivWithin ℝ k f U) U :=
    fun z hz => (iteratedFDerivWithin_of_isOpen k ho hz).symm
  exact (a.congr e).continuousAt (ho.mem_nhds hx)

variable [CompleteSpace Y]

theorem Dominated.continuous (h : Dominated μ U F b) {k : ℕ} (hk : k ≤ 6) :
    ContinuousOn (iteratedFDeriv ℝ k (fun x => ∫ w, F w x ∂μ)) U := by
  have a : ContinuousOn (fun x => ∫ w, iteratedFDeriv ℝ k (F w) x ∂μ) U := by
    intro z hz
    suffices hc : ContinuousAt (fun x => ∫ w, iteratedFDeriv ℝ k (F w) x ∂μ) z from
      hc.continuousWithinAt
    have n := h.domain.mem_nhds hz
    refine tendsto_integral_filter_of_dominated_convergence
      (F:=fun x w => iteratedFDeriv ℝ k (F w) x) b
      (mem_of_superset n fun x hx => h.measurable k hk x hx)
      (mem_of_superset n fun x hx => h.bound.mono fun _ hw => hw k hk x hx)
      h.weight ?_
    exact h.smooth.mono fun _ hw => jet_continuous h.domain hw hk hz
  exact a.congr fun _ hx => h.exchange hk hx

theorem Dominated.regular (h : Dominated μ U F b) :
    ContDiffOn ℝ 6 (fun x => ∫ w, F w x ∂μ) U := by
  have u := h.domain
  apply (contDiffOn_nat_iff_continuousOn_differentiableOn (n:=6) u.uniqueDiffOn).mpr
  constructor
  · intro k hk
    exact (h.continuous hk).congr fun z hz => iteratedFDerivWithin_of_isOpen k u hz
  intro k hk
  have a : DifferentiableOn ℝ (fun x => ∫ w, iteratedFDeriv ℝ k (F w) x ∂μ) U :=
    fun _ hz => (h.step hk hz).differentiableAt.differentiableWithinAt
  refine a.congr fun z hz => ?_
  rw [iteratedFDerivWithin_of_isOpen k u hz]
  exact h.exchange hk.le hz

end
end TargetLocalNoise

#print axioms TargetLocalNoise.jet_continuous
#print axioms TargetLocalNoise.Dominated.continuous
#print axioms TargetLocalNoise.Dominated.regular
