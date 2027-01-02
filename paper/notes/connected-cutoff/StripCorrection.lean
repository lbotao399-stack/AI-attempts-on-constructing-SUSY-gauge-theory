import CrossPhysical
import WordRate

/-! # The remaining centered boundary term on the original Wilson law

The subtraction is the actual normalized target expectation. In particular
the correction is invariant under a constant rescaling of the strip density.
-/
namespace Paper.Reflection
open Occupied MeasureTheory
open scoped ComplexOrder
noncomputable section
variable {N : ℕ+} (β : ℝ) {w : SU2 → ℝ} (hw : IsCutoff w)

/-- Connected boundary insertion divided by the tilted vacuum.
The two amplitudes use the original massless overlap kernel. -/
def stripCorrection (O : GaugeField (N*2) → Grassmann N) :=
  let u := 8 * Real.log (N.val:ℝ)^2
  let j := ⌈3072 * Real.log (N.val:ℝ)^2⌉₊
  let μ := weightLaw (wilsonFamily N β hw)
  (∫ U, (stripWeight (opposite N) u j U : ℂ) *
    (amplitude (opposite N) (fermionLinks U) (O U) -
      expectation β w O * amplitude (opposite N) (fermionLinks U) 1) ∂μ) /
    (massPartition (opposite N) (stripLaw (opposite N) u j μ) 0 : ℂ)

theorem stripCorrection_eq (O : GaugeField (N*2) → Grassmann N) (ht : Tame O) :
    let u := 8 * Real.log (N.val:ℝ)^2
    let j := ⌈3072 * Real.log (N.val:ℝ)^2⌉₊
    let μ := stripLaw (opposite N) u j (weightLaw (wilsonFamily N β hw))
    stripCorrection β hw O = baseMoment (opposite N) μ O /
      baseMoment (opposite N) μ (fun _ => 1) - expectation β w O := by
  intro u j μ
  have hr := stripLaw_regular (opposite N) u j _ (weightLaw_regular (wilsonFamily N β hw))
  have hp : (massPartition (opposite N) μ 0 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (strip_weightLaw_vacuum (wilsonFamily N β hw) (opposite N) u j).ne'
  have ho := amplitude_integrable (opposite N) hr ht
  have hv := amplitude_integrable (opposite N) hr (tame_const 1)
  unfold stripCorrection
  dsimp only
  rw [← stripLaw_integral,integral_sub ho (hv.const_mul _),integral_const_mul]
  change (baseMoment (opposite N) μ O - expectation β w O *
    baseMoment (opposite N) μ (fun _ => 1)) / (massPartition (opposite N) μ 0 : ℂ) = _
  rw [base_vacuum _ hr,sub_div,mul_div_cancel_right₀ _ hp]

variable {ι : Type*} (s : Finset ι) (l : ι → List (Component N))
    (c : ι → C(GaugeField (N*2), ℂ)) (b : Bool) (hN : Even N.val)
    (hs : ∀ i ∈ s, ∀ p ∈ l i, p ∈ timeSide N)
    (hb : ∀ i ∈ s, decide ((l i).length % 2 = 1) = b)
    (hl : ∀ i ∈ s, ∀ U V : GaugeField (N*2),
      (∀ e ∈ boundaryEdges N ∪ positiveEdges N, U e = V e) → c i U = c i V)
    {k a d : ℕ} {A : ℝ} (hA : 0 ≤ A) (hk : ∀ i ∈ s, (l i).length ≤ k)
    (hc : ∀ U, ∑ i ∈ s, ‖c i U‖ ≤ A * (N.val:ℝ)^a)

include hN hs hb hl hA hk hc in
theorem centered_reflection_bound (hn : 6 ≤ N.val) (r : ℕ) :
    let u := 8 * Real.log (N.val:ℝ)^2
    let j := ⌈3072 * Real.log (N.val:ℝ)^2⌉₊
    let μ := stripLaw (opposite N) u j (weightLaw (wilsonFamily N β hw))
    let O := wordPair (opposite N) s l c b
    let p := 2 * (a+(d+5)*k) + r
    (∀ z : ℂ, ‖z‖ < ((N.val:ℝ)^d)⁻¹ →
      (massVacuum (opposite N) μ).eval₂ (algebraMap ℝ ℂ) z ≠ 0) →
    ((p+(d+5)+9:ℕ):ℝ) ≤ Real.log (N.val:ℝ) →
    heatError N p * (2*Real.exp 1*(N.val:ℝ)^p) ≤ 1 →
    ∃ z : ℂ, 0 ≤ z ∧ (N.val:ℝ)^r * ‖z - (expectation β w O + stripCorrection β hw O)‖ ≤
      heatError N p * (2*(A*A)*Real.exp 1*(1+Real.exp 1)*(N.val:ℝ)^p) := by
  intro u j μ O p hz hp ht
  have hr := stripLaw_regular (opposite N) u j _ (weightLaw_regular (wilsonFamily N β hw))
  have h0 := strip_weightLaw_vacuum (wilsonFamily N β hw) (opposite N) u j
  refine ⟨_,physical_heat_nonneg (opposite N) hN s l c b β hw hs hb hl,?_⟩
  rw [stripCorrection_eq β hw O (wordPair_tame _ _ _ _ _),add_sub_cancel]
  exact wordPair_rate (opposite N) s l c b hA hk hc hr h0 hn hz r hp ht

end
end Paper.Reflection
