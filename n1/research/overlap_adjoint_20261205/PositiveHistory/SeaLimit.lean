import SeaMoment

/-! Passing from a joint pre-averaging bound to a selected low reading.
The exact complement is kept signed until the high estimate is applied. -/

noncomputable section
open MeasureTheory Finset Filter
open scoped Topology
namespace XuGap.PositiveHistory
set_option maxHeartbeats 1100000

variable {Ω τ : Type*} [MeasurableSpace Ω]

/-- External bins may be selected with a test that observes the same
history. The integrated scalar test is bounded by integrated variation. -/
theorem observe (μ : Measure Ω) (t : Ω → Finset τ) (g w : Ω → τ → ℂ)
    (hw : ∀ ω, ∀ b ∈ t ω, ‖w ω b‖ ≤ 1)
    (hi : Integrable (fun ω => ∑ b ∈ t ω, ‖g ω b‖) μ)
    (hm : AEStronglyMeasurable (fun ω => ∑ b ∈ t ω, w ω b * g ω b) μ) :
    Integrable (fun ω => ∑ b ∈ t ω, w ω b * g ω b) μ ∧
    ‖∫ ω, ∑ b ∈ t ω, w ω b * g ω b ∂μ‖ ≤ ∫ ω, ∑ b ∈ t ω, ‖g ω b‖ ∂μ := by
  have h (ω : Ω) : ‖∑ b ∈ t ω, w ω b * g ω b‖ ≤ ∑ b ∈ t ω, ‖g ω b‖ := by
    refine (norm_sum_le _ _).trans (sum_le_sum fun b hb => ?_)
    rw [norm_mul]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (hw ω b hb) (norm_nonneg (g ω b))
  have hg := hi.mono' hm (Filter.Eventually.of_forall h)
  exact ⟨hg,(norm_integral_le_integral_norm _).trans (integral_mono hg.norm hi h)⟩

variable {ι : Type*} {l : Filter ι}

/-- Each index can have its own probability space, bins and gauge history. -/
theorem selected_variation {Ω' : ι → Type*} [∀ j, MeasurableSpace (Ω' j)]
    (μ : ∀ j, Measure (Ω' j)) (V : ∀ j, Ω' j → ℝ)
    (D : ι → ℝ) (h0 : ∀ j ω, 0 ≤ V j ω)
    (hi : ∀ j, Integrable (V j) (μ j) ∧ (∫ ω, V j ω ∂μ j) ≤ D j)
    (h : Tendsto D l (𝓝 0)) :
    Tendsto (fun j => ∫ ω, V j ω ∂μ j) l (𝓝 0) :=
  squeeze_zero (fun j => integral_nonneg (h0 j)) (fun j => (hi j).2) h

theorem low_difference (μ : Measure Ω) (uncut low high : Ω → ℂ)
    (h : ∀ᵐ ω ∂μ, uncut ω = low ω + high ω)
    (hu : Integrable uncut μ) (hh : Integrable high μ) :
    Integrable low μ ∧ (∫ ω, ‖low ω - uncut ω‖ ∂μ) = ∫ ω, ‖high ω‖ ∂μ ∧
      ‖(∫ ω, low ω ∂μ) - (∫ ω, uncut ω ∂μ)‖ ≤ ∫ ω, ‖high ω‖ ∂μ := by
  have h1 : (fun ω => uncut ω - high ω) =ᵐ[μ] low := by
    filter_upwards [h] with ω hω
    simp [hω]
  have hl := (hu.sub hh).congr h1
  have e : (∫ ω, ‖low ω - uncut ω‖ ∂μ) = ∫ ω, ‖high ω‖ ∂μ := by
    apply integral_congr_ae
    filter_upwards [h] with ω hω
    simp [hω]
  refine ⟨hl,e,?_⟩
  rw [← integral_sub hl hu,← e]
  exact norm_integral_le_integral_norm _

/-- The actual low reading and its comparison have the full signed limit.
The high budget and the comparison budget are separate inputs. -/
theorem retain_limit (uncut low comparison : ι → ℂ) (high error : ι → ℝ) (z : ℂ)
    (hu : Tendsto uncut l (𝓝 z)) (hh : Tendsto high l (𝓝 0))
    (he : Tendsto error l (𝓝 0)) (hb : ∀ i, ‖low i - uncut i‖ ≤ high i)
    (hc : ∀ i, ‖comparison i - low i‖ ≤ error i) :
    Tendsto low l (𝓝 z) ∧ Tendsto comparison l (𝓝 z) := by
  have hL : Tendsto (fun i => low i - uncut i) l (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _) hb hh)
  have hC : Tendsto (fun i => comparison i - low i) l (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _) hc he)
  have ht : Tendsto low l (𝓝 z) := by simpa using hL.add hu
  exact ⟨ht,by simpa using hC.add ht⟩

/-- This applies to arbitrary moving inner windows satisfying the actual
second-moment budget. It makes no claim about the entire low word. -/
theorem inner_limit (s : ι → ActualU1ResidualStage) (κ P V : ι → ℝ)
    (hV : ∀ i, 0 ≤ V i) (hk : ∀ i, 0 ≤ κ i) (hP : ∀ i, 0 ≤ P i)
    (hb : ∀ i, V i ≤ (1-(s i).mass) * κ i * P i)
    (h : Tendsto (fun i => κ i * P i) l (𝓝 0)) : Tendsto V l (𝓝 0) := by
  refine squeeze_zero hV (fun i => (hb i).trans ?_) h
  apply mul_le_mul_of_nonneg_right _ (hP i)
  simpa only [one_mul] using mul_le_mul_of_nonneg_right
    (sub_le_self (1:ℝ) (residual_mass_nonneg (s i))) (hk i)

#print axioms XuGap.PositiveHistory.observe
#print axioms XuGap.PositiveHistory.selected_variation
#print axioms XuGap.PositiveHistory.low_difference
#print axioms XuGap.PositiveHistory.retain_limit
#print axioms XuGap.PositiveHistory.inner_limit

end XuGap.PositiveHistory
