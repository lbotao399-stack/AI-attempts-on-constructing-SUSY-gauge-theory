import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith

/-!
# One exception price under the unchanged probability

The two branch bounds can be chosen independently. Only the probability
of the actual failure set occurs in the result.
-/

noncomputable section
open MeasureTheory
namespace XuGap.SharpLow

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {E : Set Ω} (he : MeasurableSet E) (A B : ℝ) {f : Ω → ℝ}
include he

theorem two_prices (hf : AEMeasurable f μ) (hn : ∀ ω, 0 ≤ f ω)
    (h : ∀ᵐ ω ∂μ, (ω ∉ E → f ω ≤ A) ∧ (ω ∈ E → f ω ≤ B)) :
    Integrable f μ ∧ (∫ ω, f ω ∂μ) ≤ (1 - μ.real E) * A + μ.real E * B := by
  let g := fun ω => A + E.indicator (fun _ => B-A) ω
  have hc : Integrable (fun _ : Ω => A) μ := integrable_const _
  have hi : Integrable (E.indicator (fun _ : Ω => B-A)) μ :=
    (integrable_const _).indicator he
  have hg : Integrable g μ := hc.add hi
  have hm : f ≤ᵐ[μ] g := by
    filter_upwards [h] with ω hω
    by_cases hw : ω ∈ E
    · simp only [g,Set.indicator_of_mem hw,add_sub_cancel]
      exact hω.2 hw
    · simp only [g,Set.indicator_of_not_mem hw,add_zero]
      exact hω.1 hw
  have hfi := hg.mono' hf.aestronglyMeasurable (hm.mono fun ω hω => by
    rw [Real.norm_of_nonneg (hn ω)]
    exact hω)
  refine ⟨hfi,(integral_mono_ae hfi hg hm).trans_eq ?_⟩
  unfold g
  rw [integral_add hc hi,integral_const,integral_indicator_const _ he]
  simp only [measureReal_univ_eq_one,one_smul,smul_eq_mul]
  ring

theorem paid_event (hf : AEMeasurable f μ) (hn : ∀ ω, 0 ≤ f ω)
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (h : ∀ᵐ ω ∂μ, (ω ∉ E → f ω ≤ A) ∧ (ω ∈ E → f ω ≤ B))
    {p : ℝ} (hp : μ.real E ≤ p) :
    Integrable f μ ∧ (∫ ω, f ω ∂μ) ≤ A + p * B := by
  have hs := two_prices he A B hf hn h
  exact ⟨hs.1,hs.2.trans (add_le_add
    (mul_le_of_le_one_left hA (sub_le_self _ measureReal_nonneg))
    (mul_le_mul_of_nonneg_right hp hB))⟩

#print axioms XuGap.SharpLow.two_prices
#print axioms XuGap.SharpLow.paid_event

end XuGap.SharpLow
