import WeightedSeries
import ModeBudget
import BorelModes
import JetModes

/-!
# Independent measured suprema using vector measures

The common budget is imposed before the tests are chosen. No shared
dominating measure or Banach-valued density is supplied.
-/
noncomputable section
open UnitAddTorus MeasureTheory Finset
namespace E07.Review
variable {W V A U X : Type} [MeasurableSpace W] [NormedAddCommGroup V]
    [NormedSpace ℂ V] [CompleteSpace V] [NormedAddCommGroup X]
    {p h : ℕ} {C K b : ℝ}

theorem vector_assignment (s : Finset A) (m : A → (Fin p → ℤ) → VectorMeasure W V)
    (J : U → W → Jet p) (ψ : (Fin p → ℤ) → X)
    (hC : 0 ≤ C) (hK : 0 ≤ K) (hb : 0 ≤ b)
    (hd : ∀ u w, IsJet (h + (p+1)) (J u w))
    (hm : ∀ u x, Measurable (fun w => J u w [] x))
    (bound : ∀ u w a, a.length ≤ h + (p+1) → ‖J u w a‖ ≤ C)
    (common : ∀ v, ∃ a : A → ℝ, (∀ i ∈ s, VariationBound (m i v) (a i)) ∧
      ∑ i ∈ s, a i ≤ b * ‖ψ v‖)
    (growth : ∀ v, ‖ψ v‖ ≤ K * ((freq v : ℝ) + 1) ^ h) :
    ∃ g : A → U → VectorMeasure W V,
      (∀ i ∈ s, ∀ u, WeightedSum (m i) (fun v => budget (m i v))
        (fun v w => mFourierCoeff (J u w []) v) (g i u) ∧
          VariationBound (g i u) (budget (g i u))) ∧
      ∑ i ∈ s, sSup (Set.range (fun u => budget (g i u))) ≤
        b * (C * K * (2 * 4^p)) := by
  classical
  choose a ha hc using common
  let cost (i : A) (v : Fin p → ℤ) := if i ∈ s then budget (m i v) else 0
  have nz (i v) : 0 ≤ cost i v := by
    by_cases hi : i ∈ s
    · simp only [cost,if_pos hi]
      exact VariationBound.nonneg (VariationBound.least (ha v i hi))
    simp [cost,hi]
  have row (v) : ∑ i ∈ s, cost i v ≤ b * ‖ψ v‖ := by
    refine le_trans (sum_le_sum ?_) (hc v)
    intro i hi
    simpa only [cost,if_pos hi] using VariationBound.budget_le (ha v i hi)
  obtain ⟨sum,bd⟩ := mode_budget s cost ψ h hC hK hb nz row growth
  have pos (v : Fin p → ℤ) : 0 ≤ envelope h C v := by unfold envelope; positivity
  have ex (i : A) (u : U) : ∃ z : VectorMeasure W V, i ∈ s →
      WeightedSum (m i) (fun v => budget (m i v))
        (fun v w => mFourierCoeff (J u w []) v) z ∧
      VariationBound z (∑' v, envelope h C v * cost i v) := by
    by_cases hi : i ∈ s
    · obtain ⟨z,hz,hv⟩ := weighted_sum (fun v => VariationBound.least (ha v i hi))
        (fun v => borel_coefficient (J u) (hm u) v) pos
        (fun v w => jet_envelope (hd u w) (bound u w) v)
        (by simpa only [cost,if_pos hi] using sum i hi)
      exact ⟨z,fun _ => ⟨hz,by simp only [cost,if_pos hi]; exact hv⟩⟩
    exact ⟨0,fun e => (hi e).elim⟩
  choose g hg using ex
  refine ⟨g, fun i hi u => ⟨(hg i u hi).1,VariationBound.least (hg i u hi).2⟩,
    le_trans (sum_le_sum ?_) bd⟩
  intro i hi
  apply Real.sSup_le _ (tsum_nonneg fun v => mul_nonneg (pos v) (nz i v))
  rintro _ ⟨u,rfl⟩
  exact VariationBound.budget_le (hg i u hi).2

#print axioms E07.Review.vector_assignment
end E07.Review
