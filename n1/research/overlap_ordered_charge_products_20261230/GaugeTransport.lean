import RateSpace

/-!
# Transfer uniform estimates between weights
-/
noncomputable section
open Filter
namespace LocalCharge
variable {I E : Type} [AddCommGroup E] [Module ℂ E]

variable {P : Gauge E} {f : Filter I} {B r t : I → ℝ} {x : I → E}

theorem Gauge.Small.weaken (h : P.Small f B r x) (ht : ∀ᶠ i in f, r i ≤ t i) :
    P.Small f B t x := by
  intro k m
  obtain ⟨C, hc, est⟩ := h k m
  refine ⟨C,hc,?_⟩
  filter_upwards [ht,est] with i hi he
  exact he.trans (mul_le_mul_of_nonneg_left hi hc)

theorem Gauge.charge_error (hB : ∀ᶠ i in f, 0 ≤ B i)
    (cost : ∀ m : ℕ, ∀ᶠ i in f, B i ^ m * t i ≤ r i)
    (h : ∀ k, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ i in f, P.p k (x i) ≤ C * t i) :
    P.Small f B r x := by
  intro k m
  obtain ⟨C, hc, hx⟩ := h k
  refine ⟨C, hc, ?_⟩
  filter_upwards [hB,cost m,hx] with i hi hm he
  apply (mul_le_mul_of_nonneg_left he (pow_nonneg hi m)).trans
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left hm hc

theorem Gauge.Moderate.restrict {g : Filter I} {A} (h : P.Moderate f B A) (le : g ≤ f) :
    P.Moderate g B A := by
  intro k
  obtain ⟨l,m,C,hc,est⟩ := h k
  exact ⟨l,m,C,hc,est.filter_mono le⟩

#print axioms LocalCharge.Gauge.Small.weaken
#print axioms LocalCharge.Gauge.charge_error
#print axioms LocalCharge.Gauge.Moderate.restrict
end LocalCharge
