import SeaDisk.Missing
import ThermalWords.AdjustedPath

/-! An explicit lower growth factor comparing any two ordered masses, even at a singular endpoint. -/
noncomputable section
namespace SeaDisk
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
open XuGap.ActualFiniteSU2OverlapU01
open XuGap.ActualU1PolaritySpectralU01 XuGap.ActualU1AdmittedPolarityU01
open XuGap.ActualU1WilsonFrameU01 XuGap.ActualU1BlockShiftU01
open XuGap.ActualU2GWAlgebra XuGap.ActualU2SpinReality
open TwistedVacuum ThermalWords BoundaryWords
variable {n : ℕ} [NeZero n] {U : Config n} {β m t r : ℝ}
variable {μ ν : Fin 4} {x y : Site n}
open XuGap.OriginalMeasure LatticeGap MeasureTheory
variable {tr : Trajectory} {i N k : ℕ} {s : ℝ}
open scoped ComplexOrder

theorem scalar_step (hx : r ∈ Set.Icc (0:ℝ) 1) (p : 0 ≤ s) (q : s ≤ m) (b : m ≤ 1) :
    Real.exp ((m^2-s^2)*(1-r)) * massFactor r s ≤ massFactor r m := by
  let u := (m^2-s^2)*(1-r)
  have t : 0 ≤ u := mul_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ p q 2)) (sub_nonneg.mpr hx.2)
  have a : massFactor r s = massFactor r m - u := by unfold massFactor u; ring
  have v : massFactor r s ≤ Real.exp (-u) * massFactor r m := by
    apply le_trans _ (mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-u)) (factor_pos hx m))
    rw [a]
    linarith [mul_le_of_le_one_right t (factor_le_one hx b (p.trans q))]
  rw [Real.exp_neg,inv_mul_eq_div] at v
  rw [mul_comm]
  exact (le_div_iff₀ (Real.exp_pos u)).mp v

theorem volume_product (hn : EvenBox n) (h : gaugeDensity β U ≠ 0)
    (p : 0 ≤ s) (q : s ≤ m) (b : m ≤ 1) :
    Real.exp ((m^2-s^2)*uvScale n) * ‖vacuum U s‖^4 ≤ ‖vacuum U m‖^4 := by
  have z := mul_le_mul_of_nonneg_left (complement_floor hn h)
    (sub_nonneg.mpr (pow_le_pow_left₀ p q 2))
  apply (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr z)
    (pow_nonneg (norm_nonneg (vacuum U s)) 4)).trans
  rw [← deficit_sum h,Finset.mul_sum,Real.exp_sum,fourth (box_even hn) h p (q.trans b),
    fourth (box_even hn) h (p.trans q) b,← Finset.prod_mul_distrib]
  exact Finset.prod_le_prod (fun i _ =>
    mul_nonneg (Real.exp_pos _).le (factor_pos (eigen_window h i) s))
    (fun i _ => scalar_step (eigen_window h i) p q b)

#print axioms SeaDisk.scalar_step
#print axioms SeaDisk.volume_product

end SeaDisk
end
