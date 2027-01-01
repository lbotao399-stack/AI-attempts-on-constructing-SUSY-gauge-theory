import ChargeLimit.HarvestUniform

/-! The full signed logarithm and its intrinsic normalization at genuinely logarithmic inverse coupling. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator
namespace ChargeLimit.BoxLaw

open Chart (hessian)
open LocalResponse (Coarse steps cross spike lift)
open Fluctuation (gradient SiteColour perturb grad_tangent rateShift)
open Screening (probe shape mesh mesh_pos cosSite sinSite wilsonCost)
open GaugeWave (strand sep corr)
variable {N : ℕ+} {β C B W t : ℝ} {c : SU2 → ℝ} {i j : Fin 4}
  {P : ℝ → GaugeField N} {A : Tree.Links N} {x y cut : Lattice N}
open HardStep (measuredGauge measuredSigned paired mode schurCost coefficient)
variable {α : Type} {l : Filter α} {n : α → ℕ+} {b τ : α → ℝ}

theorem logarithm : ∃ c : SU2 → ℝ, IsCutoff c ∧
    ∃ C B : ℝ, 0 < C ∧ 0 < B ∧ Readings c C B := by
  obtain ⟨c,hc,⟨T⟩⟩ := setup
  exact ⟨c,hc,T.readings⟩

theorem Readings.joint (h : Readings c C B) (e : i ≠ j)
    (hn : Tendsto (fun y => (n y).val) l atTop)
    (hw : ∀ᶠ y in l, C * Real.log (n y).val ≤ b y) :
    Tendsto (fun y => measuredGauge (b y) c i j (n y) 0 / Real.log (n y).val) l (𝓝 0) ∧
    Tendsto (fun y => measuredSigned (b y) c i j (n y) 0 / Real.log (n y).val)
      l (𝓝 (2/(3*Real.pi^2))) ∧
    Tendsto (fun y => b y * (coefficient (b y) c i j (n y) / schurCost i j (n y) - 1) /
      Real.log (n y).val) l (𝓝 (2/(3*Real.pi^2))) := by
  have hr := (hn.eventually (eventually_ge_atTop 4)).and hw
  refine ⟨HardStep.slope (C:=B) hn ?_, HardStep.slope (C:=B) hn ?_,
    HardStep.slope (C:=B) hn ?_⟩
  · filter_upwards [hr] with y hy
    simpa only [zero_mul,sub_zero] using ((h hy.1 hy.2).2 i j e).1
  · exact hr.mono fun _ hy => ((h hy.1 hy.2).2 i j e).2.1
  exact hr.mono fun _ hy => ((h hy.1 hy.2).2 i j e).2.2

theorem Readings.at_log (h : Readings c C B) (e : i ≠ j)
    (hn : Tendsto (fun y => (n y).val) l atTop) {κ : ℝ} (hk : C ≤ κ) (hp : 0 < κ) :
    Tendsto (fun y => coefficient (κ * Real.log (n y).val) c i j (n y) / schurCost i j (n y))
      l (𝓝 (1 + 2/(3*Real.pi^2) / κ)) := by
  have hg := hn.eventually (eventually_ge_atTop 2)
  have hl : ∀ᶠ y in l, 0 < Real.log (n y).val := hg.mono fun y hy =>
    Real.log_pos (by exact_mod_cast (show 1 < (n y).val from hy))
  have ht := (h.joint (b:=fun y => κ * Real.log (n y).val) e hn
    (hl.mono fun _ hy => mul_le_mul_of_nonneg_right hk hy.le)).2.2
  apply ((ht.div_const κ).const_add 1).congr'
  filter_upwards [hl] with y hy
  field_simp
  ring

end ChargeLimit.BoxLaw
