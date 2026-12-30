import PairObserver.Tail
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! Joint cost of a bad history or a large factor on a specific occupied word. -/
noncomputable section
namespace PairObserver
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open MeasureTheory Finset Filter
variable {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
  {L : Type} [Fintype L] [DecidableEq L]
  {p a : Ω → Finset L → ℝ} {B : Set Ω} {t m R H : ℝ}

open Classical in
def rejected (p a : Ω → Finset L → ℝ) (b : Bool) (B : Set Ω) (t : ℝ) (ω : Ω) : ℝ :=
  if ω ∈ B then total (p ω) b else discard (p ω) b (a ω) t

omit [MeasurableSpace Ω] in
theorem loss_on (b : Bool) {ω : Ω} (h : ω ∈ B) :
    rejected p a b B t ω = total (p ω) b :=
  if_pos h

omit [MeasurableSpace Ω] in
theorem loss_off (b : Bool) {ω : Ω} (h : ω ∉ B) :
    rejected p a b B t ω = discard (p ω) b (a ω) t :=
  if_neg h

theorem loss_meas (b : Bool) (hp : ∀ I, Measurable fun ω => p ω I)
    (ha : ∀ I, Measurable fun ω => a ω I) (hB : MeasurableSet B) :
    Measurable (rejected p a b B t) := by
  classical
  apply Measurable.ite hB
  · exact Finset.measurable_sum _ fun i _ => hp i
  exact Finset.measurable_sum _ fun i _ =>
    Measurable.ite (measurableSet_lt measurable_const (ha i)) (hp i) measurable_const

omit [MeasurableSpace Ω] in
theorem loss_le (b : Bool) {ω : Ω} (h : ∀ i, 0 ≤ p ω i) :
    0 ≤ rejected p a b B t ω ∧ rejected p a b B t ω ≤ total (p ω) b := by
  by_cases u : ω ∈ B
  · rw [loss_on b u]
    exact ⟨total_pos h _,le_rfl⟩
  rw [loss_off b u]
  exact ⟨discard_pos h _ _ _,discard_le h _ _ _⟩

theorem loss_integrable (b : Bool) (hp : ∀ I, Measurable fun ω => p ω I)
    (ha : ∀ I, Measurable fun ω => a ω I) (hB : MeasurableSet B)
    (h : ∀ᵐ ω ∂ν, ∀ i, 0 ≤ p ω i) (hc : Integrable (fun ω => total (p ω) b) ν) :
    Integrable (rejected p a b B t) ν := by
  refine hc.mono' (loss_meas b hp ha hB).aestronglyMeasurable ?_
  filter_upwards [h] with ω u
  have r := loss_le (a:=a) (B:=B) (t:=t) b u
  rw [Real.norm_of_nonneg r.1]
  exact r.2

omit [MeasurableSpace Ω] in
theorem loss_majorant (b : Bool) {ω : Ω} (hm : 0 < m)
    (h : ∀ I, 0 ≤ p ω I) (hh : total (p ω) b ≤ H)
    (c : m * t^2 * discard (p ω) b (a ω) t ≤ envelope b (p ω) m R) :
    m * t^2 * rejected p a b B t ω ≤
      B.indicator (fun _ => m * t^2 * H) ω + envelope b (p ω) m R := by
  by_cases u : ω ∈ B
  · rw [loss_on b u,Set.indicator_of_mem u]
    exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left hh (by positivity))
      ((mul_nonneg (by positivity) (discard_pos h b _ _)).trans c)
  rwa [loss_off b u,Set.indicator_of_not_mem u,zero_add]

#print axioms PairObserver.rejected
#print axioms PairObserver.loss_on
#print axioms PairObserver.loss_off
#print axioms PairObserver.loss_meas
#print axioms PairObserver.loss_le
#print axioms PairObserver.loss_integrable
#print axioms PairObserver.loss_majorant

end PairObserver
end
