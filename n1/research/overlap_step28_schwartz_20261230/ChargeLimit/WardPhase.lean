import ChargeLimit.WardSpin
import ChargeLimit.ReflectedWave

/-! The clock factor converting the spatial and temporal
derivatives also occurs in the cutoff Euclidean waves. -/
noncomputable section
open Paper Filter Set MeasureTheory Complex
open scoped SchwartzMap Topology ContDiff InnerProductSpace
namespace ChargeLimit.LatticeWard
open Ordered
open Physical (partialTest)
variable {T : QuantumTheory} {L : Regulators} {k : ℕ}
open Physical (partial_eq partial_compact)
open Tubes FourierTransform LineDeriv
open scoped Real FourierTransform ComplexConjugate
variable {s : ℝ} {f : Test}

def axisVector (μ : Fin 4) : X := EuclideanSpace.single μ 1

def multiplier (μ : Fin 4) (p : X) := (2*π*Complex.I) * (p μ:ℂ)

lemma phase_coords (x p : X) :
    singlePhase x p = ∑ μ, (x μ:ℂ) * (clock μ * multiplier μ p) := by
  rw [singlePhase,Finset.mul_sum]
  refine Finset.sum_congr rfl fun μ _ => ?_
  by_cases h : μ = 3 <;> simp [clock,h,multiplier] <;> ring

lemma phase_translate (x p : X) (μ : Fin 4) (t : ℝ) :
    singlePhase (x + t • axisVector μ) p =
      singlePhase x p + (t:ℂ) * (clock μ * multiplier μ p) := by
  rw [phase_coords,phase_coords]
  simp only [PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,ofReal_add,add_mul,
    Finset.sum_add_distrib]
  apply congrArg (_ + ·)
  rw [Finset.sum_eq_single_of_mem μ (Finset.mem_univ μ)]
  · simp [axisVector,EuclideanSpace.single]
  exact fun i _ h => by simp [axisVector,EuclideanSpace.single,h]

def plane (s : ℝ) (p x : X) := cap (s • p) * exp (singlePhase x p)

lemma plane_smooth (s : ℝ) (p : X) : ContDiff ℝ ∞ (plane s p) :=
  contDiff_const.mul ((phase_contDiff.comp (contDiff_id.prodMk contDiff_const)).cexp)

lemma plane_deriv (s : ℝ) (p x : X) (μ : Fin 4) :
    fderiv ℝ (plane s p) x (axisVector μ) =
      clock μ * multiplier μ p * plane s p x := by
  have hd : HasDerivAt (fun t : ℝ => x + t • axisVector μ) (axisVector μ) 0 := by
    simpa only [one_smul] using! (((hasDerivAt_id' (0:ℝ)).smul_const (axisVector μ)).const_add x)
  have he := (((plane_smooth s p).differentiable (by simp) _).hasFDerivAt).comp_hasDerivAt 0 hd
  rw [zero_smul,add_zero] at he
  apply he.unique
  simp only [Function.comp_def,plane,phase_translate]
  have hr := ((((hasDerivAt_id' (0:ℝ)).ofReal_comp).mul_const
    (clock μ * multiplier μ p)).const_add (singlePhase x p)).cexp.const_mul (cap (s • p))
  simpa [mul_comm,mul_left_comm,mul_assoc] using hr

end ChargeLimit.LatticeWard
