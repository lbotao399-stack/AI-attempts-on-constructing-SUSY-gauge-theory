import StripCorrection

/-! # Uniform comparison of the centered massless form with the positive cone

For each desired precision the threshold works simultaneously for all
admissible cutoffs, couplings and word families satisfying the displayed
bounds. It does not impose a bound on the number of terms.
-/
namespace Paper.Reflection
open Occupied MeasureTheory Filter
open scoped ComplexOrder Topology
noncomputable section

theorem centered_reflection_uniform {ι : Type*} (n : ℕ → ℕ+)
    (hn : Tendsto (fun j => (n j).val) atTop atTop)
    (k a d r : ℕ) {A ε : ℝ} (hA : 0 ≤ A) (hε : 0 < ε) :
    ∀ᶠ j in atTop,
      let N := n j
      let u := 8 * Real.log (N.val:ℝ)^2
      let t := ⌈3072 * Real.log (N.val:ℝ)^2⌉₊
      Even N.val →
      ∀ (β : ℝ) {w : SU2 → ℝ} (hw : IsCutoff w),
      let μ := stripLaw (opposite N) u t (weightLaw (wilsonFamily N β hw))
      (∀ z : ℂ, ‖z‖ < ((N.val:ℝ)^d)⁻¹ →
        (massVacuum (opposite N) μ).eval₂ (algebraMap ℝ ℂ) z ≠ 0) →
      ∀ (s : Finset ι) (l : ι → List (Component N))
        (c : ι → C(GaugeField (N*2), ℂ)) (b : Bool),
      (∀ i ∈ s, ∀ p ∈ l i, p ∈ timeSide N) →
      (∀ i ∈ s, decide ((l i).length % 2 = 1) = b) →
      (∀ i ∈ s, ∀ U V : GaugeField (N*2),
        (∀ e ∈ boundaryEdges N ∪ positiveEdges N, U e = V e) → c i U = c i V) →
      (∀ i ∈ s, (l i).length ≤ k) →
      (∀ U, ∑ i ∈ s, ‖c i U‖ ≤ A * (N.val:ℝ)^a) →
      let O := wordPair (opposite N) s l c b
      ∃ z : ℂ, 0 ≤ z ∧ (N.val:ℝ)^r * ‖z - (expectation β w O + stripCorrection β hw O)‖ < ε := by
  let p := 2*(a+(d+5)*k)+r
  have ht : Tendsto (fun j => ((n j).val:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hn
  have hp := (Real.tendsto_log_atTop.comp ht).eventually
    (eventually_ge_atTop ((p+(d+5)+9:ℕ):ℝ))
  have hs := (error_times_power n hn p (2*Real.exp 1) (by positivity)).eventually
    (gt_mem_nhds zero_lt_one)
  have he := (error_times_power n hn p (2*(A*A)*Real.exp 1*(1+Real.exp 1))
    (by positivity)).eventually (gt_mem_nhds hε)
  filter_upwards [hn.eventually (eventually_ge_atTop 6),hp,hs,he] with j hj hjp hjs hje
  intro N u t hN β w hw μ hz s l c b htime hb hl hk hc O
  obtain ⟨z,hz',ha⟩ := centered_reflection_bound β hw s l c b hN htime hb hl hA hk hc
    hj r hz hjp (le_of_lt hjs)
  exact ⟨z,hz',ha.trans_lt hje⟩

end
end Paper.Reflection
