import ResidualLaw.SeaRows

/-! A common positive mass interval for the full ordered family. The
two bounds concern the original massless rows and their affine slopes.
No continuity or uniformity in the regulator index is needed. -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped Matrix Matrix.L2OpNorm
namespace XuGap
open ActualFiniteSU2OverlapU01 ActualU1SourceWellDefinedU01 ActualU1AdmittedPolarityU01
  ActualU1GaugeContinuityU01
set_option maxHeartbeats 2900000
set_option maxRecDepth 4900

variable (r : ActualU1FiniteRegulator)
local notation "Z" => denominator (n:=r.geometry.n) r.beta
local notation "μ" => linkMeasure r.geometry.n

variable {k : ℕ} (f : ℝ → r.gaugeConfig → Fin k → r.slots → ℂ)

def SeaBounded (K : ℝ) : Prop :=
  (∀ i, SeaRow r (fun t U => f t U i)) ∧
  ∀ U, gaugeDensity r.beta U ≠ 0 → ‖f 0 U‖ ≤ K ∧ ‖f 1 U - f 0 U‖ ≤ K

theorem sea_rows_affine (h : ∀ i, SeaRow r (fun t U => f t U i)) :
    ∃ u v : r.gaugeConfig → Fin k → r.slots → ℂ, Continuous u ∧ Continuous v ∧
      ∀ t U, gaugeDensity r.beta U ≠ 0 → f t U = u U + (t:ℂ) • v U := by
  choose u v hu hv he using h
  refine ⟨fun U i => u i U,fun U i => v i U,continuous_pi hu,continuous_pi hv,?_⟩
  intro t U hU
  exact funext fun i => he i t U hU

theorem sea_rows_bounded (h : ∀ i, SeaRow r (fun t U => f t U i)) :
    ∃ K, SeaBounded r f K := by
  obtain ⟨u,v,hu,hv,he⟩ := sea_rows_affine r f h
  obtain ⟨K,hK⟩ := isCompact_univ.exists_bound_of_continuousOn hu.continuousOn
  obtain ⟨L,hL⟩ := isCompact_univ.exists_bound_of_continuousOn hv.continuousOn
  refine ⟨max K L,h,fun U hU => ?_⟩
  simp only [he 0 U hU,he 1 U hU,Complex.ofReal_zero,Complex.ofReal_one,zero_smul,
    one_smul,add_zero,add_sub_cancel_left]
  exact ⟨(hK U trivial).trans (le_max_left _ _),(hL U trivial).trans (le_max_right _ _)⟩

theorem sea_rows_move {K : ℝ} (h : SeaBounded r f K) (t : ℝ)
    (U : r.gaugeConfig) (hU : gaugeDensity r.beta U ≠ 0) :
    ‖f t U - f 0 U‖ ≤ |t| * K := by
  obtain ⟨u,v,_,_,he⟩ := sea_rows_affine r f h.1
  have h1 := (h.2 U hU).2
  simp only [he 0 U hU,he 1 U hU,he t U hU,Complex.ofReal_zero,Complex.ofReal_one,
    zero_smul,one_smul,add_zero,add_sub_cancel_left,norm_smul,Complex.norm_real,Real.norm_eq_abs] at h1 ⊢
  exact mul_le_mul_of_nonneg_left h1 (abs_nonneg _)

theorem sea_rows_integrable (h : ∀ i, SeaRow r (fun t U => f t U i)) (t : ℝ) :
    Integrable (fun U => sea_density r t U (f t U)) μ := by
  obtain ⟨u,v,hu,hv,he⟩ := sea_rows_affine r f h
  exact sea_density_integrable r t _ _ (hu.add (continuous_const.smul hv)) (he t)

theorem sea_interval (K : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ t : ℝ in 𝓝 0, ∀ k (f : ℝ → r.gaugeConfig → Fin k → r.slots → ℂ),
      SeaBounded r f K → SeaClose r t ε (f 0) (f t) := by
  obtain ⟨d,hd,hδ⟩ := ((eventually_mem_nhdsWithin.and
    ((sea_all_degrees r K he).filter_mono (nhdsWithin_le_nhds (s := Ioi 0)))).exists)
  have pos : (0:ℝ) < d := hd
  have hlim : Tendsto (fun t : ℝ => |t| * K) (𝓝 0) (𝓝 0) := by
    simpa using ((continuous_id.abs.mul continuous_const : Continuous (fun t : ℝ => |t| * K)).tendsto 0)
  filter_upwards [Metric.ball_mem_nhds (0:ℝ) pos,hlim.eventually (gt_mem_nhds pos)] with t ht hk
  intro k g h
  apply hδ k t (by simpa [Metric.mem_ball,Real.dist_eq] using ht) _ _
  · exact fun U hU => ⟨(h.2 U hU).1,(sea_rows_move r g h t U hU).trans_lt hk⟩
  · exact sea_rows_integrable r g h.1 0
  · exact sea_rows_integrable r g h.1 t

#print axioms XuGap.SeaBounded
#print axioms XuGap.sea_rows_affine
#print axioms XuGap.sea_rows_bounded
#print axioms XuGap.sea_rows_move
#print axioms XuGap.sea_rows_integrable
#print axioms XuGap.sea_interval
end XuGap
