import TargetThinSinglets.Growth

/-! At fixed period both the lattice volume per insertion and its reciprocal have subexponential growth. -/

namespace TargetThinSinglets
noncomputable section
open Finset Filter MeasureTheory Paper TargetMassCoefficients
open TargetCenteredSusceptibility DoubledMassTarget DoubledMassNativePhase
open DoubledMassNativeJets DoubledMassNativeIntegrability DoubledMassNativeReparam
open TargetBilinearContacts TargetThinOrders TargetThinPolynomials TargetReconstruction
open scoped Matrix.Norms.L2Operator Topology ComplexOrder
variable {N : ℕ+} {β : ℝ} {c : SU2 → ℝ} {Z : Matrix Paper.Field Paper.Field ℂ}
variable {R : ℕ → ℕ+} {d : ℝ}

def volume (d : ℝ) (N : ℕ+) (j : ℕ) : ℝ := ((d / (N : ℝ))^4)^j

theorem volume_pos (hd : 0 < d) (N : ℕ+) (j : ℕ) : 0 < volume d N j := by
  unfold volume
  positivity

theorem volume_slow (hk : Tendsto (fun n => (R n : ℝ)) atTop atTop)
    (d : ℝ) (j : ℕ) :
    slow (fun n => (R n : ℝ)) (fun n => volume d (R n) j) := by
  have e : slow (fun n => (R n : ℝ)) (fun n => (R n : ℝ)⁻¹) := by
    refine (slow.const hk (1:ℝ)).bound ?_
    filter_upwards [hk.eventually (eventually_ge_atTop 1)] with n h
    exact ⟨by positivity,inv_le_one_of_one_le₀ h⟩
  simpa only [volume,div_eq_mul_inv] using (((slow.const hk d).mul e).pow hk 4).pow hk j

theorem inverse_slow (hk : Tendsto (fun n => (R n : ℝ)) atTop atTop)
    (d : ℝ) (j : ℕ) :
    slow (fun n => (R n : ℝ)) (fun n => (volume d (R n) j)⁻¹) := by
  have e : slow (fun n => (R n : ℝ)) (fun n => (R n : ℝ)) := by
    simpa only [Real.rpow_one] using slow.real_pow hk 1
  simpa only [volume,← inv_pow,mul_inv_rev,inv_inv,div_eq_mul_inv] using
    ((e.mul (slow.const hk d⁻¹)).pow hk 4).pow hk j

end
end TargetThinSinglets

#print axioms TargetThinSinglets.volume
#print axioms TargetThinSinglets.volume_pos
#print axioms TargetThinSinglets.volume_slow
#print axioms TargetThinSinglets.inverse_slow
