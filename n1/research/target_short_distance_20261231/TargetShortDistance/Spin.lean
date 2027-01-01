import TargetShortDistance.AxisSpace
import Step22AuthorSpinKernelMinimal

/-! Free Majorana propagator and the stated magnetic row in the author's gamma basis. -/

namespace TargetReconstruction.ShortTest
open Complex MeasureTheory Filter Paper
open scoped Topology SchwartzMap InnerProductSpace ComplexConjugate
noncomputable section

variable {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V} {G : Points V}
  {j : (Field → ℂ) →ₗ[ℂ] V}

def temporal : Matrix (Fin 4) (Fin 4) ℂ := gamma 3 * (-chargeConj)

def propagator (c : ℂ) (x y : Space) (i k : Fin 4) : ℂ :=
  c * (∑ μ, ((x μ - y μ : ℝ) : ℂ) * (gamma μ * (-chargeConj)) i k) / (‖x-y‖ : ℂ)^4

def spinK (c : ℂ) : Two := fun x y =>
  ∑ i, ∑ k, magneticSpinRow i * propagator c x y i k * magneticSpinRow k

theorem spin_cont (c : ℂ) {x y : Space} (h : y 3 < x 3) (i k : Fin 4) :
    ContinuousAt (fun w : Space × Space => propagator c w.1 w.2 i k) (x,y) := by
  unfold propagator
  apply ContinuousAt.div
  · apply continuousAt_const.mul
    unfold ContinuousAt
    refine tendsto_finsetSum _ fun μ _ => ?_
    have co : Continuous (fun w : Space × Space => w.1 μ - w.2 μ) :=
      ((PiLp.continuous_apply 2 _ μ).comp continuous_fst).sub
        ((PiLp.continuous_apply 2 _ μ).comp continuous_snd)
    exact (Complex.continuous_ofReal.comp co).continuousAt.mul continuousAt_const
  · fun_prop
  exact pow_ne_zero 4 (length_eq h)

theorem spin_axis_entry (c : ℂ) (t u : ℝ) (h : u < t) (i k : Fin 4) :
    propagator c (t • time) (u • time) i k =
      (c / ((t - u : ℝ):ℂ)^3) * temporal i k := by
  rw [propagator,len_time t u h,Finset.sum_eq_single (3:Fin 4)]
  · rw [coord_time,coord_time,if_pos rfl,if_pos rfl]
    have nz := Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr h.ne')
    unfold temporal
    field_simp
  · intro μ _ hn
    simp only [coord_time,if_neg hn,sub_zero,Complex.ofReal_zero,zero_mul]
  simp

theorem spin_axis (c : ℂ) : Axis (spinK c) (2*c) 3 where
  smooth := by
    intro x y e
    unfold spinK ContinuousAt
    refine tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun k _ => ?_
    exact (continuousAt_const.mul (spin_cont c e i k)).mul continuousAt_const
  timeLaw := by
    intro t u h
    have hf := author_magnetic_spin_row
    change (∑ i, ∑ k, magneticSpinRow i * temporal i k * magneticSpinRow k) = 2 at hf
    change (∑ i, ∑ k, magneticSpinRow i * propagator c (t • time) (u • time) i k *
      magneticSpinRow k) = _
    rw [mul_div_assoc,← hf,Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [spin_axis_entry c t u h]
    ring

end
end TargetReconstruction.ShortTest
