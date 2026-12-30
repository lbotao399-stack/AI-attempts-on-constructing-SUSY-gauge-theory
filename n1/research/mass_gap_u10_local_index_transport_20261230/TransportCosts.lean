import XuGap.TransportLevel

/-! Sum the level bounds without an independence hypothesis. -/
noncomputable section
namespace XuGap.LocalIndex
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open MeasureTheory
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}


def success (L : ℕ → Level Ω) (t : ℕ) (x : Ω) :=
  ∀ j ∈ Finset.range t, good (L j) x

def losses (L : ℕ → Level Ω) (t : ℕ) (x : Ω) :=
  ∑ j ∈ Finset.range t, pool (L j) x

def funded (μ : Measure Ω) (L : ℕ → Level Ω) (t : ℕ) :=
  ∀ j ∈ Finset.range t, bill μ (L j)

variable {L : ℕ → Level Ω} {t : ℕ}

omit [MeasurableSpace Ω] in
theorem losses_nonneg (L : ℕ → Level Ω) (t : ℕ) (x : Ω) :
    0 ≤ losses L t x :=
  Finset.sum_nonneg (fun _ _ => pool_nonneg _ _)

theorem failure_cost (hb : funded μ L t) {x : Ω} (hx : ¬success L t x) :
    1 ≤ losses L t x := by
  unfold success at hx
  push_neg at hx
  obtain ⟨j, hj, h⟩ := hx
  exact (bad_level (hb j hj) h).trans
    (Finset.single_le_sum (f := fun k => pool (L k) x)
      (fun _ _ => pool_nonneg _ _) hj)

theorem losses_int (hb : funded μ L t) : Integrable (losses L t) μ :=
  integrable_finset_sum _ (fun j hj => pool_int (hb j hj))

theorem losses_bound (hb : funded μ L t) :
    (∫ x, losses L t x ∂μ) ≤ ∑ j ∈ Finset.range t, debit (L j) := by
  unfold losses
  rw [integral_finset_sum _ (fun j hj => pool_int (hb j hj))]
  exact Finset.sum_le_sum (fun j hj => pool_bound (hb j hj))

theorem pay_indicator [IsProbabilityMeasure μ] (hb : funded μ L t)
    {g : Ω → ℝ} (hg : Integrable g μ) (h : ∀ᵐ x ∂μ, 0 ≤ g x ∧ (success L t x → 1 ≤ g x)) :
    1 - ∑ j ∈ Finset.range t, debit (L j) ≤ ∫ x, g x ∂μ := by
  have hi : (∫ _ : Ω, (1:ℝ) ∂μ) ≤ (∫ x, g x + losses L t x ∂μ) := by
    apply integral_mono_ae (integrable_const _) (hg.add (losses_int hb))
    filter_upwards [h] with x hx
    by_cases hx' : success L t x
    · exact (hx.2 hx').trans (le_add_of_nonneg_right (losses_nonneg L t x))
    · exact (failure_cost hb hx').trans (le_add_of_nonneg_left hx.1)
  rw [integral_add hg (losses_int hb)] at hi
  have ho : (∫ _ : Ω, (1:ℝ) ∂μ) = 1 := by simp
  rw [ho] at hi
  linarith only [hi, losses_bound hb]

#print axioms XuGap.LocalIndex.success
#print axioms XuGap.LocalIndex.losses
#print axioms XuGap.LocalIndex.funded
#print axioms XuGap.LocalIndex.losses_nonneg
#print axioms XuGap.LocalIndex.failure_cost
#print axioms XuGap.LocalIndex.losses_int
#print axioms XuGap.LocalIndex.losses_bound
#print axioms XuGap.LocalIndex.pay_indicator

end XuGap.LocalIndex
end
