import ThermalWords.Sharp
import ThermalWords.Filling

/-! At finite time the response is a strict contraction on the entire link space, including outside the collar. -/
noncomputable section
namespace ThermalWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1PolaritySpectralU01
open TwistedVacuum PairedWords
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
variable {n : ℕ} [NeZero n] {H : Op n} (h : H.IsHermitian)
open XuGap.ActualU1PolarityConvergenceU01 XuGap.ActualU1AdmittedPolarityU01
open XuGap.ActualU2GWAlgebra

theorem response_strict (u x : ℝ) : |response u x| < 1 := by
  have p : 0 < share u x := by unfold share; positivity
  have q : share u x < 1 :=
    (div_lt_one (by positivity : 0 < Real.exp (2*u*x) + 1)).2 (lt_add_one _)
  rw [response,abs_lt]
  constructor <;> linarith

theorem switch_strict (u : ℝ) : ‖switch h u‖ < 1 := by
  let d := fun i => response u (h.eigenvalues i)
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ (fun i => |d i|)
    Finset.univ_nonempty
  rw [switch_spec]
  exact (spec_bound h (abs_nonneg (d i)) (fun j => hi j (Finset.mem_univ _))).trans_lt
    (response_strict _ _)

theorem switch_star (u : ℝ) : star (switch h u) = switch h u := by
  rw [switch_spec]
  unfold spec
  rw [star_mul,star_mul,star_star,← mul_assoc]
  have a (d : Slot n → ℝ) : star (Matrix.diagonal fun i => (d i:ℂ)) =
      Matrix.diagonal fun i => (d i:ℂ) := by
    ext i j
    by_cases t : i=j <;> simp [Matrix.star_apply,Matrix.diagonal,t,Ne.symm]
  rw [a]

theorem complement_strict (u : ℝ) : ‖1 - soft (filling h u)‖ < 1 := by
  let S := switch h u
  have t : 1 - soft (filling h u) = (1/2:ℂ) • (1 - chir*S) := by
    change 1 - (1/2:ℂ) • (1 + chir*S) = _
    module
  rw [t,norm_smul,norm_div,norm_one,Complex.norm_ofNat]
  have p : ‖chir*S‖ < 1 := (norm_mul_le _ _).trans_lt
    (by rw [chir_norm,one_mul]; exact switch_strict _ _)
  have q := norm_sub_le (1:Op n) (chir*S)
  rw [norm_one] at q
  linarith

#print axioms ThermalWords.response_strict
#print axioms ThermalWords.switch_strict
#print axioms ThermalWords.switch_star
#print axioms ThermalWords.complement_strict

end ThermalWords
end
