import Endpoint.Original
import Endpoint.Linear
import Endpoint.Threshold
import Endpoint.Control
import ExteriorRead.Conclusion

/-! All positions in the joint observable, original contacts and a selected event of any mass. -/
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

theorem conclusion (hm : 0 < m) (hq : 0 < q) (hd : 0 ≤ d) (hc : 0 ≤ C)
    (hp : ∀ᵐ x ∂μ, 0 < n x)
    (hn : Integrable (fun x => g x^2 * n x) μ)
    (ho : Integrable (fun x => g x^2 * o x) μ)
    (hz : AEStronglyMeasurable (fun x => (g x*z x)^2 / n x) μ)
    (h : ∀ᵐ x ∂μ, 0 ≤ o x ∧ Nonempty (Receipt m d R (n x) (o x) (z x) A))
    (h₀ : (∫ x, g x^2*n x ∂μ) ≤ C) (h₁ : (∫ x, g x^2*o x ∂μ) ≤ C * (m/q))
    (hr : R^2 ≤ q*W)
    (ha : Integrable (fun x => χ x^2*n x) μ)
    (hb : AEStronglyMeasurable (fun x => χ x*(g x*z x)) μ) :
    Integrable (fun x => (g x*z x)^2 / n x) μ ∧
    (∫ x, (g x*z x)^2 / n x ∂μ) ≤ 2*A^2 * (C + 2*d*W*C) ∧
    Integrable (fun x => χ x*(g x*z x)) μ ∧
    (∫ x, χ x*(g x*z x) ∂μ)^2 ≤
      (∫ x, χ x^2*n x ∂μ) * (2*A^2 * (C + 2*d*W*C)) := by
  obtain ⟨e,k⟩ := physical hm hq hd hc hp hn ho hz h h₀ h₁ hr
  obtain ⟨j,r⟩ := select_mean hp ha hb e
  exact ⟨e,k,j,r.trans (mul_le_mul_of_nonneg_left k
    (integral_nonneg_of_ae (hp.mono fun _ p => mul_nonneg (sq_nonneg _) p.le)))⟩

#print axioms Endpoint.conclusion

end Endpoint
end
