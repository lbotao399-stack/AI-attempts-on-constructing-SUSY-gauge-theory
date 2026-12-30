import PairObserver.Events

/-! A weighted event estimate with the original measure of the selected set. No division by a parity probability. -/
noncomputable section
namespace PairObserver
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open MeasureTheory Finset Filter
variable {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
  {L : Type} [Fintype L] [DecidableEq L] {e f m R : ℝ}
  {p v χ : Ω → Finset L → ℝ}

def expense (L : Type) [Fintype L] (e f m R t u : ℝ) :=
  e * (m*t) + f * (2*m*t + 4*R^2*Fintype.card L*u)

theorem average_law (b : Bool) (hm : 0 < m)
    (hp : ∀ᵐ ω ∂ν, ∀ I, 0 ≤ p ω I)
    (hv : AEStronglyMeasurable (fun ω => sumSq b (p ω) (v ω)) ν)
    (hi : ∀ j, Integrable (fun ω => total (p ω) j) ν)
    (h : ∀ᵐ ω ∂ν, m*sumSq b (p ω) (v ω) ≤
      e*(m*total (p ω) b) + f*envelope b (p ω) m R) :
    Integrable (fun ω => sumSq b (p ω) (v ω)) ν ∧
    m*(∫ ω, sumSq b (p ω) (v ω) ∂ν) ≤
      expense L e f m R (∫ ω, total (p ω) b ∂ν) (∫ ω, total (p ω) (!b) ∂ν) := by
  have j := ((hi b).const_mul m).const_mul e
  have k := (hi b).const_mul (2*m)
  have r := (hi (!b)).const_mul (4*R^2*Fintype.card L)
  have t := (k.add r).const_mul f
  have d : Integrable (fun ω => m*sumSq b (p ω) (v ω)) ν := by
    refine (j.add t).mono' (aestronglyMeasurable_const.mul hv) ?_
    filter_upwards [hp,h] with ω u y
    rw [Real.norm_of_nonneg (mul_nonneg hm.le
      (show 0 ≤ sumSq b (p ω) (v ω) from
        sum_nonneg fun i _ => mul_nonneg (u i) (sq_nonneg _)))]
    exact y
  have g := integral_mono_ae d (j.add t) h
  dsimp only [Pi.add_apply] at g t
  rw [integral_const_mul, integral_add j t, integral_const_mul, integral_const_mul,
    integral_const_mul,integral_add k r, integral_const_mul, integral_const_mul] at g
  refine ⟨?_,g⟩
  simpa only [← mul_assoc,inv_mul_cancel₀ hm.ne',one_mul] using d.const_mul m⁻¹

theorem weighted_law (b : Bool) (hm : 0 < m)
    (hp : ∀ᵐ ω ∂ν, ∀ I, 0 ≤ p ω I)
    (hv : AEStronglyMeasurable (fun ω => sumSq b (p ω) (v ω)) ν)
    (hi : ∀ j, Integrable (fun ω => total (p ω) j) ν)
    (h : ∀ᵐ ω ∂ν, m*sumSq b (p ω) (v ω) ≤
      e*(m*total (p ω) b) + f*envelope b (p ω) m R)
    (hc : Integrable (fun ω => sumSq b (p ω) (χ ω)) ν)
    (hd : AEStronglyMeasurable (fun ω => sumMix b (p ω) (χ ω) (v ω)) ν) :
    Integrable (fun ω => sumMix b (p ω) (χ ω) (v ω)) ν ∧
    m*(∫ ω, sumMix b (p ω) (χ ω) (v ω) ∂ν)^2 ≤
      (∫ ω, sumSq b (p ω) (χ ω) ∂ν) *
      expense L e f m R (∫ ω, total (p ω) b ∂ν) (∫ ω, total (p ω) (!b) ∂ν) := by
  obtain ⟨a,c⟩ := average_law b hm hp hv hi h
  obtain ⟨i,k⟩ := marked_estimate b hp hc hd a
  refine ⟨i,(mul_le_mul_of_nonneg_left k hm.le).trans ?_⟩
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left c
  exact integral_nonneg_of_ae (hp.mono fun _ u =>
    sum_nonneg fun i _ => mul_nonneg (u i) (sq_nonneg _))

#print axioms PairObserver.expense
#print axioms PairObserver.average_law
#print axioms PairObserver.weighted_law

end PairObserver
end
