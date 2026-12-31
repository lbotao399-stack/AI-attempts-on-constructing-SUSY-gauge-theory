import SparseRunning.Interpolation
import SparseRunning.Tensor

/-! A diagonal six-dimensional generator. The observation is contraction with two all-ones rows. -/

noncomputable section

open Filter Topology Set MeasureTheory Function
open scoped ENNReal
open LatticeDag LatticeDag.Flow

namespace SparseRunning

def rate (i : Fin 6) : ℂ := ((2^i.val : ℕ) : ℂ) * unitPhase
def diag (i j : Fin 6) : ℂ := if i = j then rate i else 0

def waves (x : Table 6) (r : ℝ) (p : Fin 6 × Fin 6) :=
  x p * Complex.exp (-(rate p.1 + rate p.2) * Real.log r)

def total : Table 6 →L[ℂ] ℂ := LinearMap.toContinuousLinearMap
  { toFun := fun y => ∑ p, y p
    map_add' := fun _ _ => Finset.sum_add_distrib
    map_smul' := by intro a y; simp [Finset.mul_sum] }

theorem diag_act (x : Table 6) (p : Fin 6 × Fin 6) :
    (-(left diag + right diag)) x p = - (rate p.1 + rate p.2) * x p := by
  change -((∑ k, diag p.1 k * x (k,p.2)) + (∑ k, diag p.2 k * x (p.1,k))) = _
  simp [diag, ite_mul, add_mul]

theorem waves_ode (x : Table 6) {r : ℝ} (p : 0 < r) :
    HasDerivAt (waves x) ((r⁻¹ : ℝ) • ((-(left diag + right diag)) (waves x r))) r := by
  refine hasDerivAt_pi.mpr fun ij => ?_
  have d := (((Real.hasDerivAt_log p.ne').ofReal_comp.const_mul
    (-(rate ij.1 + rate ij.2))).cexp).const_mul (x ij)
  refine d.congr_deriv ?_
  simp only [Pi.smul_apply, diag_act, waves, Complex.real_smul]
  push_cast
  ring

theorem sample_waves (i : Fin 21) (m : ℕ) :
    Complex.exp (-(rate (index i).val.1 + rate (index i).val.2) *
      Real.log (radius 1 m)) = phase i ^ m := by
  rw [phase, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
  simp only [rate, radius, Real.log_exp, freq]
  push_cast
  ring

end SparseRunning

#print axioms SparseRunning.diag_act
#print axioms SparseRunning.waves_ode
#print axioms SparseRunning.sample_waves
