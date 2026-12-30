import PairObserver.Uniform
import PairObserver.Weighted

/-! Integration under the actual finite measure. The two neighborhood masses are on the opposite parity. -/
noncomputable section
namespace PairObserver
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open MeasureTheory Finset Filter
variable {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
  {L μ : Type} [Fintype L] [DecidableEq L] [Fintype μ]
  {p v : Ω → Finset L → ℝ} {w : Ω → Finset L → μ → ℝ}
  {u V s a z m : ℝ}

theorem integral_pay {f g h : Ω → ℝ} (s a z u V : ℝ)
    (hf : Integrable f ν) (hg : Integrable g ν) (hh : Integrable h ν) :
    let A := fun ω => s * pay a z u V (f ω) (g ω) (h ω)
    Integrable A ν ∧
    (∫ ω, A ω ∂ν) = s * pay a z u V (∫ ω, f ω ∂ν) (∫ ω, g ω ∂ν) (∫ ω, h ω ∂ν) := by
  have t := hf.const_mul (u^2)
  have r := hg.const_mul (2*V^2)
  have d := (t.add r).const_mul (a^2)
  dsimp only [Pi.add_apply] at d
  have e := hh.const_mul (2*z^2)
  refine ⟨(d.add e).const_mul s,?_⟩
  dsimp only [pay]
  rw [integral_const_mul,integral_add d e,integral_const_mul,integral_add t r,
    integral_const_mul,integral_const_mul,integral_const_mul]

theorem moments (b : Bool)
    (hp : ∀ᵐ ω ∂ν, ∀ I, 0 ≤ p ω I)
    (hv : AEStronglyMeasurable (fun ω => sumSq b (p ω) (v ω)) ν)
    (hi : ∀ j, Integrable (fun ω => total (p ω) j) ν)
    (hw : Integrable (fun ω => extras b (w ω)) ν)
    (hm : 0 < m)
    (h : ∀ᵐ ω ∂ν, m * sumSq b (p ω) (v ω) ≤
        12*s^2 * pay a z u V (m * total (p ω) b)
          (Fintype.card L * total (p ω) (!b)) (extras b (w ω))) :
    Integrable (fun ω => sumSq b (p ω) (v ω)) ν ∧
    m * (∫ ω, sumSq b (p ω) (v ω) ∂ν) ≤
    12*s^2 * pay a z u V (m * (∫ ω, total (p ω) b ∂ν))
      (Fintype.card L * (∫ ω, total (p ω) (!b) ∂ν)) (∫ ω, extras b (w ω) ∂ν) := by
  obtain ⟨j,k⟩ := integral_pay (12*s^2) a z u V ((hi b).const_mul m)
    ((hi (!b)).const_mul (Fintype.card L : ℝ)) hw
  have d : Integrable (fun ω => m * sumSq b (p ω) (v ω)) ν := by
    refine j.mono' (aestronglyMeasurable_const.mul hv) ?_
    filter_upwards [hp,h] with ω t l
    rw [Real.norm_of_nonneg (mul_nonneg hm.le
      (show 0 ≤ sumSq b (p ω) (v ω) from
        sum_nonneg fun i _ => mul_nonneg (t i) (sq_nonneg _)))]
    exact l
  have x := (integral_mono_ae d j h).trans_eq k
  rw [integral_const_mul,integral_const_mul,integral_const_mul] at x
  refine ⟨?_,x⟩
  simpa only [← mul_assoc,inv_mul_cancel₀ hm.ne',one_mul] using d.const_mul m⁻¹

#print axioms PairObserver.integral_pay
#print axioms PairObserver.moments

end PairObserver
end
