import Endpoint.Selected

/-! The number of positions and height spaces may vary with the draw. Only the scalar readings must be measurable. -/
noncomputable section
namespace Endpoint
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open MeasureTheory Filter
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {m d R W C : ℝ} {n o z : Ω → ℝ}
variable {g : Ω → ℝ} {A q : ℝ}
variable {χ : Ω → ℝ}

structure Receipt (m d R n o z D : ℝ) where
  ι : Type
  σ : Type
  E : Type
  index : Fintype ι
  decidable : DecidableEq ι
  finite : Fintype σ
  add : NormedAddCommGroup E
  field : NormedSpace ℂ E
  t : σ
  Y : (ι → σ) → E
  f : (ι → Option σ) → ℂ
  W : ℝ
  parts : ∀ s ∈ sublists ι, Face Y f t s m d R n o W
  remaining : z = excess (deviation Y f) (loss Y f parts)
  pos : 0 ≤ W
  same : budget ι W ≤ D

theorem Receipt.price {n o z : ℝ} (H : Receipt m d R n o z A)
    (hm : 0 < m) (hd : 0 ≤ d) (hn : 0 < n) (ho : 0 ≤ o) :
    m * (z^2/n) ≤ 2*A^2 * (m*n + 2*d*R^2*o) := by
  letI := H.index
  letI := H.decidable
  letI := H.finite
  letI := H.add
  letI := H.field
  rw [H.remaining]
  have h := H.pos
  refine (face_divided H.Y H.f H.parts h hm hd hn ho).trans ?_
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by unfold budget; positivity)
      H.same 2) (by norm_num)) (by positivity)

theorem physical (hm : 0 < m) (hq : 0 < q) (hd : 0 ≤ d) (hc : 0 ≤ C)
    (hp : ∀ᵐ x ∂μ, 0 < n x)
    (hn : Integrable (fun x => g x^2 * n x) μ)
    (ho : Integrable (fun x => g x^2 * o x) μ)
    (hz : AEStronglyMeasurable (fun x => (g x*z x)^2 / n x) μ)
    (h : ∀ᵐ x ∂μ, 0 ≤ o x ∧ Nonempty (Receipt m d R (n x) (o x) (z x) A))
    (h₀ : (∫ x, g x^2*n x ∂μ) ≤ C) (h₁ : (∫ x, g x^2*o x ∂μ) ≤ C * (m/q))
    (hr : R^2 ≤ q*W) :
    Integrable (fun x => (g x*z x)^2 / n x) μ ∧
    (∫ x, (g x*z x)^2 / n x ∂μ) ≤ 2*A^2 * (C + 2*d*W*C) := by
  refine contact hm hq hd hc hp hn ho hz ?_ h₀ h₁ hr
  filter_upwards [h,hp] with x H p
  obtain ⟨a,⟨s⟩⟩ := H
  exact s.price hm hd p a

#print axioms Endpoint.Receipt
#print axioms Endpoint.Receipt.price
#print axioms Endpoint.physical

end Endpoint
end
