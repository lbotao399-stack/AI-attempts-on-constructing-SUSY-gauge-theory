import XuGap.TransportMargins
import XuGap.TransportDepth

/-! Raw local estimates at one scale with explicit arithmetic margins. -/
noncomputable section
namespace XuGap.LocalIndex
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open MeasureTheory
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}


def tag (c : Mark Ω) (x : ℝ) :=
  ∃ β : ℝ, (3/10)*x ≤ β ∧
    ((c.rate = (9/10)*β ∧ c.cap = 16) ∨
      ∃ k : ℝ, 0 < k ∧ c.rate = k*β ∧ 72/5 ≤ k*c.cap)

structure Receipt (μ : Measure Ω) (l : Level Ω) (D x : ℝ) : Prop where
  pos : 0 ≤ x
  penalty : l.penalty = (4+1/4)*x
  sites : (l.count:ℝ) ≤ D * Real.exp (4*x)
  costs : ∀ i ∈ Finset.range l.count, tag (l.test i) x
  finite : ∀ i ∈ Finset.range l.count, Integrable (raw (l.test i)) μ
  estimate : ∀ i ∈ Finset.range l.count, (∫ w, raw (l.test i) w ∂μ) ≤ Real.exp (x/20)

theorem receipt_bill {l : Level Ω} {D x : ℝ} (h : Receipt μ l D x) :
    bill μ l := by
  intro i hi
  rw [h.penalty]
  obtain ⟨β,hβ,(⟨hr,hc⟩ | ⟨k,hk,hr,hc⟩)⟩ := h.costs i hi
  · exact square_price h.pos hβ hr hc (h.finite i hi) (h.estimate i hi)
  · exact linear_price h.pos hβ hk hr hc (h.finite i hi) (h.estimate i hi)

theorem receipt_debit {l : Level Ω} {D x k δ : ℝ} {j : ℕ}
    (h : Receipt μ l D x) (hD : 0 ≤ D) (hx : k + (j:ℝ)*δ ≤ x) :
    debit l ≤ (D * Real.exp (-(1/4*k))) * Real.exp (-(1/4*δ))^j := by
  exact mesh_debit hD h.sites h.penalty.ge (by norm_num) hx

#print axioms XuGap.LocalIndex.tag
#print axioms XuGap.LocalIndex.Receipt
#print axioms XuGap.LocalIndex.receipt_bill
#print axioms XuGap.LocalIndex.receipt_debit

end XuGap.LocalIndex
end
