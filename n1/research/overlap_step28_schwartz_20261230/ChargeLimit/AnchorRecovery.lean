import ChargeLimit.AnchorGauge

/-! Every successful sequence of trials, however chosen, converges after fixing the response phase. The eventual upper bound is uniform over all trials at the same stage. -/
noncomputable section
open Paper Filter MeasureTheory
open scoped SchwartzMap Topology InnerProductSpace
namespace ChargeLimit.Stability
open Physical GNS Ordered OneField
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {u x : Fit}

open Realization
variable {T : QuantumTheory} {B : TestFamily} {m m' : Word → ℂ}

namespace Port
variable (p : Port B) (W : SectorBase T) (V : Kinematics T)

variable {ι : Type} {l : Filter ι} {M : ι → Word → ℂ} {X : ι → Fit}
  {C δ ε : ℝ}

theorem calibrated_error (hw : u 2 ≠ 0) (h : p.Bound m u C) (hg : p.Accuracy m m' δ)
    (hd : 0 ≤ δ) (hc : 12*C*δ ≤ 1) (he : 0 ≤ ε) (hh : 2*C*(ε+δ*(1+6*‖u‖)) < ‖u 2‖)
    (hx : ∀ i, ‖atFit m' (p.probe i) x‖ ≤ ε^2) :
    x 2 ≠ 0 ∧ ‖Ordered.normalize x - Ordered.normalize u‖ ≤ factor u * (2*C*(ε+δ*(1+6*‖u‖))) := by
  obtain ⟨_,ht,ha⟩ := p.perturb h hg hd hc he hx
  exact normalize_le hw ht ha hh

theorem uniform (hw : u 2 ≠ 0) (h : p.Bound m u C) (hm : Screen.Wordwise l M m)
    (hε : 0 < ε) : ∃ r : ℝ, 0 < r ∧ ∀ᶠ i in l, ∀ x : Fit,
      (∀ j, ‖atFit (M i) (p.probe j) x‖ ≤ r) →
        x 2 ≠ 0 ∧ ‖Ordered.normalize x - Ordered.normalize u‖ < ε := by
  let d := fun r : ℝ => 2*C*(r+r*(1+6*‖u‖))
  have ht : Tendsto d (𝓝[>] 0) (𝓝 0) := by
    have hd : Continuous d := by unfold d; fun_prop
    simpa [d] using (hd.tendsto 0).mono_left nhdsWithin_le_nhds
  have ha : ∀ᶠ r : ℝ in 𝓝[>] 0, 12*C*r < 1 := by
    have hn : Tendsto (fun r : ℝ => 12*C*r) (𝓝[>] 0) (𝓝 0) := by
      have hi : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
      simpa only [mul_zero] using hi.const_mul (12*C)
    exact hn.eventually (gt_mem_nhds one_pos)
  have hf : ∀ᶠ r : ℝ in 𝓝[>] 0, factor u * d r < ε :=
    (ht.const_mul _).eventually (gt_mem_nhds (by rw [mul_zero]; exact hε))
  have hr : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r := self_mem_nhdsWithin
  obtain ⟨r,hr',hc,hh,hg⟩ := (hr.and (ha.and ((ht.eventually
    (gt_mem_nhds (norm_pos_iff.mpr hw))).and hf))).exists
  refine ⟨r^2,sq_pos_of_pos hr',?_⟩
  filter_upwards [p.accuracy_eventually hm hr'] with i hi
  intro x hx
  obtain ⟨hx',he⟩ := p.calibrated_error hw h hi hr'.le hc.le hr'.le hh hx
  exact ⟨hx',he.trans_lt hg⟩

theorem recovery (hw : u 2 ≠ 0) (h : p.Bound m u C) (hm : Screen.Wordwise l M m)
    (hx : ∀ j, Tendsto (fun i => atFit (M i) (p.probe j) (X i)) l (𝓝 0)) :
    (∀ᶠ i in l, X i 2 ≠ 0) ∧ Tendsto (Ordered.normalize ∘ X) l (𝓝 (Ordered.normalize u)) := by
  have he (ε : ℝ) (hε : 0 < ε) : ∀ᶠ i in l, X i 2 ≠ 0 ∧
      dist (Ordered.normalize (X i)) (Ordered.normalize u) < ε := by
    obtain ⟨r,hr,ht⟩ := p.uniform hw h hm hε
    have hu : ∀ᶠ i in l, ∀ j, ‖atFit (M i) (p.probe j) (X i)‖ ≤ r :=
      eventually_all.mpr fun j => (hx j).norm.eventually
        (ge_mem_nhds (by rw [norm_zero]; exact hr))
    filter_upwards [ht,hu] with i hi hj
    rw [dist_eq_norm]
    exact hi _ hj
  exact ⟨(he 1 one_pos).mono fun _ => And.left,
    Metric.tendsto_nhds.mpr fun ε hε => (he ε hε).mono fun _ => And.right⟩

end Port

end ChargeLimit.Stability
