import D4Bridge.PeriodWeights

/-! Charge a bad set only at indices where its measured size already fits its allocation. Measurable hulls permit outer-measure estimates. -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)

def tailAllowance (j : ℕ) := periodWeight j / ((j:ℝ)+1)

theorem tail_allowance_pos (j : ℕ) : 0 < tailAllowance j :=
  div_pos (periodWeight_pos j) (by positivity)

def coveredTail (j : ℕ) (A : Set Ω) :=
  if μ A ≤ ENNReal.ofReal (tailAllowance j) then toMeasurable μ A else ∅

theorem tail_cover (j : ℕ) (A : Set Ω) :
    MeasurableSet (coveredTail μ j A) ∧
    ENNReal.ofReal ((j:ℝ)+1) * μ (coveredTail μ j A) ≤ ENNReal.ofReal (periodWeight j) := by
  unfold coveredTail
  split_ifs with h
  · refine ⟨measurableSet_toMeasurable μ A,?_⟩
    rw [measure_toMeasurable]
    apply le_trans (mul_le_mul_of_nonneg_left h (zero_le _))
    rw [← ENNReal.ofReal_mul (by positivity),tailAllowance,
      mul_div_cancel₀ _ (by positivity : (j:ℝ)+1 ≠ 0)]
  exact ⟨MeasurableSet.empty,by simp⟩

def tailCost (A : ℕ → Set Ω) (x : Ω) :=
  ∑' j : ℕ, ENNReal.ofReal ((j:ℝ)+1) * (coveredTail μ j (A j)).indicator (1 : Ω → ℝ≥0∞) x

theorem tail_cost_bound (A : ℕ → Set Ω) :
    Measurable (tailCost μ A) ∧ (∫⁻ x, tailCost μ A x ∂μ) ≤ 1 := by
  have m (j : ℕ) : Measurable ((coveredTail μ j (A j)).indicator (1 : Ω → ℝ≥0∞)) :=
    measurable_const.indicator (tail_cover μ j _).1
  have hm (j : ℕ) : Measurable (fun x => ENNReal.ofReal ((j:ℝ)+1) *
      (coveredTail μ j (A j)).indicator (1 : Ω → ℝ≥0∞) x) :=
    measurable_const.mul (m j)
  refine ⟨Measurable.ennreal_tsum hm,?_⟩
  unfold tailCost
  rw [lintegral_tsum (fun j => (hm j).aemeasurable),← periodWeight_mass]
  apply ENNReal.tsum_le_tsum
  intro j
  rw [lintegral_const_mul _ (m j),lintegral_indicator_one (tail_cover μ j _).1]
  exact (tail_cover μ j _).2

theorem cost_exclusion (A : ℕ → Set Ω) {j : ℕ} {x : Ω}
    (h : μ (A j) ≤ ENNReal.ofReal (tailAllowance j))
    (k : tailCost μ A x < ENNReal.ofReal ((j:ℝ)+1)) : x ∉ A j := by
  intro hx
  have m : x ∈ coveredTail μ j (A j) := by
    rw [coveredTail,if_pos h]
    exact subset_toMeasurable μ _ hx
  have t := (ENNReal.le_tsum (f := fun i : ℕ => ENNReal.ofReal ((i:ℝ)+1) *
    (coveredTail μ i (A i)).indicator (1 : Ω → ℝ≥0∞) x) j).trans_lt k
  simp [Set.indicator_of_mem m] at t

#print axioms XuGap.NativeSchwartz.tailAllowance
#print axioms XuGap.NativeSchwartz.tail_allowance_pos
#print axioms XuGap.NativeSchwartz.coveredTail
#print axioms XuGap.NativeSchwartz.tail_cover
#print axioms XuGap.NativeSchwartz.tailCost
#print axioms XuGap.NativeSchwartz.tail_cost_bound
#print axioms XuGap.NativeSchwartz.cost_exclusion
end XuGap.NativeSchwartz
