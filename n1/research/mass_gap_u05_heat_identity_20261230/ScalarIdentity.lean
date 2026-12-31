import ThermalWords.Partition
import ThermalWords.ThermalTrace

/-! Integrating the Schwinger equation for the top coefficient. The denominator in the ratio is strictly positive. -/
noncomputable section
namespace ThermalWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function
open XuGap.ActualFiniteSU2OverlapU01
open TwistedVacuum PairedWords
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
variable {n : ℕ} {A : Type} [NormedRing A] [NormedAlgebra ℂ A]
variable (F : Fermions (Slot n) A)
open XuGap.ActualU2SpinReality
variable {H : Op n}
variable [NeZero n] [CompleteSpace A]
variable {V K : A} {u : ℝ} {R : Op n}
variable (a : H.IsHermitian)

theorem partition_complex (u : ℝ) :
    HasDerivAt (fun t => (partition a t:ℂ))
      ((H * filling a u).trace * (partition a u:ℂ)) u := by
  have g := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt u (partition_derive a u)
  rw [trace_filling, mul_comm]
  simpa only [Complex.ofRealCLM_apply,Complex.ofReal_mul,Function.comp_def] using g

theorem leading_value (h : Filled F occupation) (v : BaseState F V) (hv : F.vacuum V = 1)
    (e : Hᵀ * J = J * H) (he : Even n) (u : ℝ) :
    leading F V H u = (partition a u:ℂ) := by
  let f (t : ℝ) := leading F V H t / (partition a t:ℂ)
  have p (t : ℝ) : (partition a t:ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (partition_pos a t).ne'
  have q (t : ℝ) : HasDerivAt f 0 t := by
    convert (leading_derive F h e v (filling_solves a t)).div (partition_complex a t) (p t)
      using 1
    ring
  have c : f u = f 0 := is_const_of_deriv_eq_zero (fun t => (q t).differentiableAt)
    (fun t => (q t).deriv) u 0
  have z : f 0 = 1 := by
    apply (div_eq_one_iff_eq (p 0)).2
    rw [leading_start F h v hv e he, partition_start]
    norm_num
  exact (div_eq_one_iff_eq (p u)).1 (c.trans z)

#print axioms ThermalWords.partition_complex
#print axioms ThermalWords.leading_value

end ThermalWords
end
