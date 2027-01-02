import SelectedSector.MeanPrimitive

/-! The aggregate empty reading converges by the physical shell
estimate. No convergence of a moving field coefficient and no
exchange of period and cutoff limits. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 900000

variable {E V Y G : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    [AddCommGroup Y] [Module ℂ Y] [Fintype G]
    {b : Y →ₗ[ℂ] E} {q : E →ₗ[ℂ] V} {neutral : Submodule ℂ E}
    {A : Rotations b q neutral G}
variable {ξ ξP : ℂ} (P : Periodic A ξ ξP)

theorem Periodic.aggregate : Tendsto (P.observed P.m 1) atTop (𝓝 ξ) := by
  have h := invariant_limit q b neutral P.m A.shell.scalar_exact P.kill P.average
    (fun _ => A.averaged _) P.average_closed
  have he := (P.mean_error P.m 1).add (h.const_add (ξ*1))
  simpa only [sub_add_cancel,mul_one,zero_add,add_zero] using he

variable {Period Cutoff : Type*} {p : Filter Period}
    {c : Period → Filter Cutoff} {d : Period → ℕ}

/-- One sequence of actual retained pairs of indices. The cutoff
is chosen after fixing the period, always in the same event. -/
theorem Periodic.aggregate_limit
    (hd : Tendsto d p atTop) (reading : Period → Cutoff → ℝ)
    (W b C : ℝ) (hw : 0 ≤ W) (hb : 0 < b) (hC : 0 < C)
    (h : ∀ᶠ D in p, ∀ᶠ t in c D, b / C ≤ reading D t)
    (hm : ∀ ε : ℝ, 0 < ε → ∃ᶠ D in p, ∃ᶠ t in c D,
      ‖(reading D t : ℂ) - P.observed P.m 1 (d D) * (W:ℂ)‖ < ε) :
    0 < W ∧ b / (C*W) ≤ ξ.re ∧ 0 < ξ.re ∧ ξ.im = 0 := by
  have hlim := (P.aggregate.comp hd).mul_const (W:ℂ)
  have a (ε : ℝ) (he : 0 < ε) : ∃ y : ℝ, b / C ≤ y ∧ ‖(y:ℂ) - ξ * (W:ℂ)‖ < ε := by
    have hh := half_pos he
    have hh' := Metric.tendsto_nhds.mp hlim _ hh
    obtain ⟨D,hD,k,j⟩ := ((hm _ hh).and_eventually (h.and hh')).exists
    obtain ⟨t,ht,hy⟩ := (hD.and_eventually k).exists
    rw [←dist_eq_norm] at ht
    refine ⟨reading D t,hy,?_⟩
    rw [←dist_eq_norm]
    exact lt_of_le_of_lt (dist_triangle _ _ _) ((add_lt_add ht j).trans_eq (add_halves ε))
  choose y hy e using fun n : ℕ => a (1 / (n + 1 : ℝ)) (by positivity)
  apply NativeWardScalar947.actual_roster_complex_lower (pFilter:=(atTop:Filter ℕ)) y W b C hw hb hC ξ ξP P.same
    (Eventually.of_forall hy)
  rw [P.same]
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  exact squeeze_zero (fun _ => norm_nonneg _) (fun n => (e n).le)
    tendsto_one_div_add_atTop_nhds_zero_nat

#print axioms XuGap.SelectedSector.Periodic.aggregate
#print axioms XuGap.SelectedSector.Periodic.aggregate_limit
end XuGap.SelectedSector
