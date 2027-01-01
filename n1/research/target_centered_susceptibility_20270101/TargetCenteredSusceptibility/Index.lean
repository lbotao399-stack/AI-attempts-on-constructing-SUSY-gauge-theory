import TargetCenteredSusceptibility.Grading

/-! The determinant phase for the actual cut under the index divisibility condition. -/

namespace TargetCenteredSusceptibility
namespace DoubledMassNativePhase
open Paper Matrix Complex Polynomial MeasureTheory
open DoubledMassTarget DoubledMassNativeJets
open scoped Matrix.Norms.L2Operator ComplexOrder BigOperators
noncomputable section
variable {N : ℕ+}

set_option maxHeartbeats 1000000 in
theorem signedV_phase (cut : Lattice N) (U : GaugeField N)
    (h : Regular U) (k : ℤ) (hidx : latticeIndex cut U = 4*k) :
    gluinoIntegral cut U (-1) 0=1 := by
  let P := positivePart cut U
  let G : FieldOp N := onSpin gammaFive
  let R : FieldOp N := onSpin realForm
  let S := cfc Real.sign (hermitianWilson cut U)
  have safe := YM.CF.Lat.band adjointHom U cut (plaq_regular U h)
  have hP : P*P=P := safe.projection.isIdempotentElem
  have hPh : P.IsHermitian := Matrix.isHermitian_iff_isSelfAdjoint.mpr safe.projection.isSelfAdjoint
  have hS : 2 • P - 1 = S := by
    change 2 • YM.CF.projector (YM.CF.Lat.frame adjointHom U cut).H - 1 = S
    unfold YM.CF.projector
    dsimp [S]
    rw [polarity_is safe,hermitian_is]
    module
  have hR : Sᵀ*R=R*S := by
    -- Dᵀ C=C D, V=γ5 S, Cγ5=R and γ5ᵀ C=R.
    have e := overlap_transpose cut U h
    unfold overlap at e
    simp only [transpose_smul,transpose_add,transpose_one,transpose_mul,
      spin_transpose,five_transpose,smul_mul_assoc,mul_smul_comm,
      add_mul,mul_add,one_mul,mul_one] at e
    rw [mul_assoc,spin_mul,five_charge,charge_five_real,← mul_assoc,spin_mul,
      charge_five_real] at e
    have e' := smul_right_injective (FieldOp N) (by norm_num : (1/2:ℝ) ≠ 0) e
    exact add_left_cancel e'
  have hPT : Pᵀ*R=R*P := by
    have hS' : (2:ℂ) • P - 1 = S := by simpa [two_smul] using hS
    rw [← hS',transpose_sub,transpose_smul,transpose_one,sub_mul,mul_sub,
      one_mul,mul_one,smul_mul_assoc,mul_smul_comm] at hR
    have e : (2:ℂ) • (Pᵀ*R) = (2:ℂ) • (R*P) := sub_left_inj.mp hR
    have e' := congrArg (fun X : FieldOp N => (1/2:ℂ) • X) e
    simpa [smul_smul] using e'
  have phase : det (phaseW P)=det (phaseW (fiveP N)) := by
    rw [phaseW_det P hPh hP,phaseW_det _ (fiveP_star N) (fiveP_sq N)]
    have hi := index_rank cut U h
    have hr : trace P=(P.rank:ℂ) := YM.CF.Index.Section.trace_rank safe.projection.isIdempotentElem
    have ht : trace (fiveP N)-trace P=4*(k:ℂ) := by
      rw [fiveP,trace_smul,trace_add,smul_eq_mul,hr]
      rw [hidx] at hi
      change 4*(k:ℂ)=(1/2)*trace G+(1/2)*trace (1:FieldOp N)-(P.rank:ℂ) at hi
      change (1/2)*(trace (1:FieldOp N)+trace G)-(P.rank:ℂ)=4*(k:ℂ)
      linear_combination -hi
    let z : ℂ := ((Real.pi/2:ℝ):ℂ)*I
    change Complex.exp (z*trace P)=Complex.exp (z*trace (fiveP N))
    have e : z*trace (fiveP N)=z*trace P+(k:ℂ)*(2*Real.pi*I) := by
      dsimp [z]
      push_cast
      linear_combination ((Real.pi:ℂ)/2*I)*ht
    rw [e,Complex.exp_add,Complex.exp_int_mul_two_pi_mul_I,mul_one]
  have hPf : pfaffian (pairs N) (R*S)=pfaffian (pairs N) (R*G) := by
    have a := pfaffian_congr (pairs N) (-R) (phaseW P)
    have b := pfaffian_congr (pairs N) (-R) (phaseW (fiveP N))
    rw [phaseW_congr P R hP hPT,hS] at a
    rw [phaseW_congr (fiveP N) R (fiveP_sq N) (fiveP_transpose N)] at b
    have e : 2 • fiveP N-1=G := by
      unfold fiveP G
      module
    rw [e] at b
    rw [a,b,phase]
  have hM : massive cut U (-1)=G*S := by
    unfold massive overlap G S
    norm_num
    module
  unfold gluinoIntegral
  rw [add_zero,hM,← mul_assoc,spin_mul,charge_five_real]
  change pfaffian (pairs N) (R*S)/pfaffian (pairs N) (onSpin chargeConj)=1
  rw [hPf]
  change pfaffian (pairs N) (onSpin realForm*onSpin gammaFive)/_=1
  rw [spin_mul,five_real_charge,div_self charge_ne]

end
end DoubledMassNativePhase
end TargetCenteredSusceptibility

#print axioms TargetCenteredSusceptibility.DoubledMassNativePhase.signedV_phase
