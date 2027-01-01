import TargetCenteredSusceptibility.Phase

/-! Chirality and the signed overlap involution. -/

namespace TargetCenteredSusceptibility
namespace DoubledMassNativePhase
open Paper Matrix Complex Polynomial MeasureTheory
open DoubledMassTarget DoubledMassNativeJets
open scoped Matrix.Norms.L2Operator ComplexOrder BigOperators
noncomputable section
variable {N : ℕ+}

theorem charge_five_real : chargeConj*gammaFive=realForm := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [chargeConj,gammaFive,realForm,Matrix.mul_apply,Fin.sum_univ_four]

theorem five_real_charge : realForm*gammaFive=chargeConj := by
  rw [← charge_five_real,mul_assoc,five_sq,mul_one]

def fiveP (N : ℕ+) : FieldOp N := (1/2:ℂ) • (1+onSpin gammaFive)

theorem fiveP_sq (N : ℕ+) : fiveP N * fiveP N = fiveP N := by
  have h : onSpin (N:=N) gammaFive*onSpin gammaFive=1 := by
    rw [spin_mul,five_sq,spin_one]
  unfold fiveP
  simp only [smul_mul_assoc,mul_smul_comm,mul_add,add_mul,
    one_mul,mul_one,h]
  module

theorem fiveP_star (N : ℕ+) : (fiveP N).IsHermitian := by
  have h : star (onSpin (N:=N) gammaFive)=onSpin gammaFive := by
    rw [← spin_is,YM.CF.Lat.spin_adj]
    congr 1
    exact YM.CF.gradingAdj
  apply Matrix.isHermitian_iff_isSelfAdjoint.mpr
  change star (fiveP N)=fiveP N
  unfold fiveP
  rw [star_smul,star_add,star_one,h]
  norm_num

theorem fiveP_transpose (N : ℕ+) :
    (fiveP N)ᵀ*onSpin realForm=onSpin realForm*fiveP N := by
  unfold fiveP
  simp only [transpose_smul,transpose_add,transpose_one,spin_transpose,
    five_transpose,smul_mul_assoc,mul_smul_comm,add_mul,mul_add,one_mul,mul_one]
  rw [spin_mul,spin_mul,five_real]

def signedV (cut : Lattice N) (U : GaugeField N) : FieldOp N :=
  onSpin gammaFive * cfc Real.sign (hermitianWilson cut U)

theorem signedV_unit (cut : Lattice N) (U : GaugeField N) (h : Regular U) :
    star (signedV cut U)*signedV cut U=1 ∧ signedV cut U*star (signedV cut U)=1 := by
  have e := Paper.overlap_form cut U h
  obtain ⟨V,h1,h2,hv⟩ := e
  have eq : V=signedV cut U := by
    unfold overlap at hv
    unfold signedV
    have e := congrArg (fun A : FieldOp N => (2:ℝ) • A) hv
    simp only [smul_smul,show (2:ℝ)*(1/2)=1 by norm_num,one_smul] at e
    exact add_left_cancel e.symm
  exact ⟨eq ▸ h1,eq ▸ h2⟩

end
end DoubledMassNativePhase
end TargetCenteredSusceptibility

#print axioms TargetCenteredSusceptibility.DoubledMassNativePhase.charge_five_real
#print axioms TargetCenteredSusceptibility.DoubledMassNativePhase.five_real_charge
#print axioms TargetCenteredSusceptibility.DoubledMassNativePhase.fiveP
#print axioms TargetCenteredSusceptibility.DoubledMassNativePhase.fiveP_sq
#print axioms TargetCenteredSusceptibility.DoubledMassNativePhase.fiveP_star
#print axioms TargetCenteredSusceptibility.DoubledMassNativePhase.fiveP_transpose
#print axioms TargetCenteredSusceptibility.DoubledMassNativePhase.signedV
#print axioms TargetCenteredSusceptibility.DoubledMassNativePhase.signedV_unit
