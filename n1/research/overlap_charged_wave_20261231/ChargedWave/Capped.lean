import ChargedWave.OnePrice

/-! A deterministic two-column example with the original quarter caps and a stationary odd column. It is a test of the implications between estimates. -/

noncomputable section

open Filter Topology Set MeasureTheory Function
open scoped ENNReal
open LatticeDag LatticeDag.Flow
open scoped SchwartzMap
open GoT GoT.Theory LatticeGap LatticeDag.BoundsSplit LatticeDag.NameList
open LatticeDag.FieldNodes LatticeDag.Decay LatticeDag.Charges
open SparseRunning
namespace ChargedWave

def gain (j : ℕ) : ℝ := 1 / (2 * ((j:ℝ)+4))
def sampleStep (j : ℕ) : Step := ⟨1 + gain j, gain j⟩

theorem cap (j : ℕ) :
    |(sampleStep j).diag-1| ≤ 1/4 ∧ |(sampleStep j).mix| ≤ 1/4 := by
  have h : 0 < gain j := by unfold gain; positivity
  simp only [sampleStep,add_sub_cancel_left,abs_of_pos h,and_self]
  unfold gain
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith [Nat.cast_nonneg (α := ℝ) j]

theorem lambda (j : ℕ) : (sampleStep j).even = ((j:ℝ)+5) / ((j:ℝ)+4) := by
  unfold Step.even sampleStep gain
  dsimp
  have p : 0 < (j:ℝ) + 4 := by positivity
  field_simp
  ring

theorem sample_weights (q : ℕ) :
    weight sampleStep q Step.even = ((q:ℝ)+4)/4 ∧ weight sampleStep q Step.odd = 1 := by
  constructor
  · induction q with
    | zero => norm_num [weight]
    | succ j ih =>
      rw [weight,Finset.prod_range_succ,← weight,ih,lambda]
      push_cast
      have p : 0 < (j:ℝ) + 4 := by positivity
      field_simp
      ring
  · simp [weight,Step.odd,sampleStep]

def sampleChart : Chart := ⟨id, fun _ _ => sampleStep, fun _ _ j => j+4⟩

theorem sample_price (m i N : ℕ) : Price sampleChart (1/4) 1 0 m i N := by
  have p (j : ℕ) (_ : j < m) : 0 < (sampleStep j).even := by rw [lambda]; positivity
  have e := exp_cost p
  rw [(sample_weights _).1] at e
  refine ⟨?_,?_,p,?_⟩
  · norm_num [Chart.ratio,sampleChart]; linarith
  · norm_num [Chart.ratio,sampleChart]; linarith [Nat.cast_nonneg (α := ℝ) m]
  · simp only [Chart.ratio,sampleChart,id_eq,Nat.cast_zero,zero_add,← e,Real.log_exp,sub_self,abs_zero,le_refl]

end ChargedWave

#print axioms ChargedWave.cap
#print axioms ChargedWave.lambda
#print axioms ChargedWave.sample_weights
#print axioms ChargedWave.sample_price
