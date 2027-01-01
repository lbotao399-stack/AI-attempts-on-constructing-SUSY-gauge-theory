import LatticeDag.PeriodicAlgebra
import B7ActualOldVacuumTwoCutMagneticSeamLink432

/-! Exact original embedded fundamental plaquette center sign. This
retains the sign discarded only in the original adjoint plaquette lemma.
Source-only original target dependencies. -/
noncomputable section
namespace B7ActualOldOriginalP
open LatticeGap XuGap.ActualFiniteSU2OverlapU01
open XuGap.ActualU1AdjointAlgebraU01 XuGap.ActualU1GaugeAdmissionU01 LatticeDag.Periodic
open scoped Matrix BigOperators
variable {n:ℕ}[NeZero n]

def embeddedSeamSign (x:Site n)(μ ν:Fin 4):ℂ:=
  if ((μ=0 ∧ ν=1) ∨ (μ=1 ∧ ν=0)) ∧
    (coord x μ).val+1=n ∧ (coord x ν).val+1=n then -1 else 1

theorem actual_step_middle (x:Site n)(μ ν:Fin 4):
    star (fundamental (step x μ))*fundamental (step x ν)=
      embeddedSeamSign x μ ν • (fundamental (step x ν)*star (fundamental (step x μ))):=by
  by_cases hμ:(coord x μ).val+1=n <;> by_cases hν:(coord x ν).val+1=n
  all_goals
    fin_cases μ <;> fin_cases ν <;>
      simp_all [step,embeddedSeamSign,Magnetic.omega,Magnetic.omega0,Magnetic.omega1,
        fund_inv,fund_one]
  all_goals
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [fundamental,XuGap.ActualSU2HaarU01.mat,colorBasis,Matrix.mul_apply,Matrix.star_eq_conjTranspose,
        Matrix.conjTranspose_apply,Fin.sum_univ_two,Matrix.smul_apply,Matrix.vecMul,dotProduct,Complex.I_sq]

def physicalPlaquette (U:Config n)(x:Site n)(μ ν:Fin 4):SU2:=
  Magnetic.seamLink U x μ * Magnetic.seamLink U (advance x μ) ν *
    (Magnetic.seamLink U x ν * Magnetic.seamLink U (advance x ν) μ)⁻¹

theorem actual_embedded_plaquette_eq (U:Config n)(x:Site n)(μ ν:Fin 4)(h:μ≠ν):
    plaquette (Magnetic.lift U) (Magnetic.embed x) μ ν=
      embeddedSeamSign x μ ν • fundamental (physicalPlaquette U x μ ν):=by
  simp only [plaquette,Magnetic.lift,fold_embed,fold_step,twist_embed,twist_step,
    physicalPlaquette,seamLink_eq,step_other x h,step_other x h.symm,
    fund_mul,fund_inv,star_mul,star_star,fund_one,star_one,one_mul,mul_one,mul_assoc]
  rw [←mul_assoc (star (fundamental (step x μ))) (fundamental (step x ν)),
      actual_step_middle x μ ν]
  simp [mul_smul_comm,smul_mul_assoc,mul_assoc]

end B7ActualOldOriginalP
