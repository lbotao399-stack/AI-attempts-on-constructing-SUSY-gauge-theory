import ChargeLimit.FlowCut

/-! Realize decaying symbols in the bicommutant by norm approximation.
Every fixed vector reads the value at zero momentum. -/
noncomputable section
open Paper Filter MeasureTheory Set Complex WeakDual
open scoped Topology InnerProductSpace SchwartzMap FourierTransform ContDiff
namespace ChargeLimit.Heat
open Spectral
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {R : Rep E} {φ : R.Character} {p : Fin 4 → ℝ} {z : Four}

open Ordered

lemma smear_fixed (R : Rep E) (f : Test) {v : E} (hv : v ∈ R.fixedSpace) :
    (R.A (𝓕 f)).val v = f 0 • v := by
  have he : (∫ x, (𝓕 f : Test) x) = f 0 := by
    have h : freq 0 = 0 := by ext; simp [freq]
    simpa [h,lorentzForm] using fourier_phase f 0
  rw [R.A_apply]
  change ∀ a, R.U a v = v at hv
  simp_rw [hv]
  rw [integral_smul_const,he]

theorem Vanishing.realize {w : X → ℂ} (hw : Vanishing w) (hr : Forward R) :
    ∃ b : R.algebra, (∀ φ : R.Character, φ b = signal R w φ) ∧
      ∀ v ∈ R.fixedSpace, b.val v = w 0 • v := by
  choose f hf hu using fun n => hw.approx hr (node_pos n)
  let a (n : ℕ) := R.A (𝓕 (f n))
  have ht : Tendsto node atTop (𝓝 0) := node_tendsto.mono_right nhdsWithin_le_nhds
  have hd (n : ℕ) (φ : R.Character) : dist (signal R w φ) (φ (a n)) < node n := by
    rw [dist_eq_norm]
    exact hu n φ
  have hc : CauchySeq a := by
    apply Metric.cauchySeq_iff.mpr
    intro ε he
    obtain ⟨N,hN⟩ := eventually_atTop.mp
      (ht.eventually (gt_mem_nhds (half_pos he)))
    refine ⟨N,fun i hi j hj => ?_⟩
    rw [dist_eq_norm]
    refine lt_of_le_of_lt (character_norm (add_nonneg (node_pos i).le (node_pos j).le) ?_)
      ((add_lt_add (hN i hi) (hN j hj)).trans_eq (add_halves ε))
    intro φ
    rw [map_sub,← dist_eq_norm]
    exact (dist_triangle_left _ _ _).trans (add_le_add (hd i φ).le (hd j φ).le)
  obtain ⟨b,hb⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨b,fun φ => ?_,fun v hv => ?_⟩
  · refine tendsto_nhds_unique ((φ.val.continuous.tendsto _).comp hb) ?_
    apply Metric.tendsto_nhds.mpr
    intro ε he
    filter_upwards [ht.eventually (gt_mem_nhds he)] with n hn
    rw [dist_comm]
    exact (hd n φ).trans hn
  refine tendsto_nhds_unique_of_eventuallyEq
    (((R.eval v).continuous.tendsto _).comp hb) tendsto_const_nhds ?_
  filter_upwards with n
  change (R.A (𝓕 (f n))).val v = _
  rw [smear_fixed _ _ hv,hf]

namespace Forward
variable (hr : Forward R) {w : X → ℂ}

def lift (hr : Forward R) (hw : Vanishing w) : R.algebra := (hw.realize hr).choose

lemma character (hw : Vanishing w) (φ : R.Character) :
    φ (hr.lift hw) = signal R w φ := (hw.realize hr).choose_spec.1 φ

lemma fixed (hw : Vanishing w) {v : E} (hv : v ∈ R.fixedSpace) :
    (hr.lift hw).val v = w 0 • v := (hw.realize hr).choose_spec.2 v hv

end Forward
end ChargeLimit.Heat
