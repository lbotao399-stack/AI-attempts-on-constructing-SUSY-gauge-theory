import TargetCenteredSusceptibility.Integrated
import Paper.Index

/-! Phase and determinant of a Hermitian projection. -/

namespace TargetCenteredSusceptibility
namespace DoubledMassNativePhase
open Paper Matrix Complex Polynomial MeasureTheory
open DoubledMassTarget DoubledMassNativeJets
open scoped Matrix.Norms.L2Operator ComplexOrder BigOperators
noncomputable section
variable {N : ℕ+}

def phaseW (P : FieldOp N) : FieldOp N := 1+(I-1) • P

theorem phaseW_sq (P : FieldOp N) (hp : P*P=P) :
    phaseW P * phaseW P = 1-2 • P := by
  unfold phaseW
  simp only [mul_add,add_mul,one_mul,mul_one,smul_mul_assoc,mul_smul_comm,
    hp]
  have hi : (I-1)*(I-1)+(I-1)+(I-1)=(-2:ℂ) := by
    linear_combination I_sq
  calc
    _ = 1+((I-1)*(I-1)+(I-1)+(I-1)) • P := by module
    _ = _ := by rw [hi]; module

theorem phaseW_congr (P R : FieldOp N) (hp : P*P=P)
    (ht : Pᵀ*R=R*P) :
    (phaseW P)ᵀ*(-R)*phaseW P=R*(2 • P-1) := by
  have hw : (phaseW P)ᵀ*R=R*phaseW P := by
    unfold phaseW
    simp only [transpose_add,transpose_one,transpose_smul,add_mul,mul_add,
      smul_mul_assoc,mul_smul_comm,one_mul,mul_one,ht]
  rw [mul_neg,hw,neg_mul,mul_assoc,phaseW_sq P hp,mul_sub,mul_one,mul_smul_comm]
  rw [mul_sub,mul_smul_comm,mul_one]
  abel

/-- Determinant of W is exactly the rank phase, via the same finite
Hermitian exponential diagonalization already used in Paper.Chiral. -/
theorem phaseW_det (P : FieldOp N) (hh : P.IsHermitian) (hp : P*P=P) :
    det (phaseW P)=Complex.exp (((Real.pi/2:ℝ):ℂ)*I*trace P) := by
  let V := hh.eigenvectorUnitary
  let d := diagonal fun i => (hh.eigenvalues i:ℂ)
  have hs : P=V.val*d*star V.val := hh.spectral_theorem
  have hU : V.val*star V.val=1 := V.property.2
  have hU' : star V.val*V.val=1 := V.property.1
  have hl : star V.val*P=d*star V.val := by
    calc
      _ = (star V.val*V.val)*d*star V.val := by rw [hs]; noncomm_ring
      _ = _ := by rw [hU',one_mul]
  have hr : P*V.val=V.val*d := by
    calc
      _ = V.val*d*(star V.val*V.val) := by rw [hs]; noncomm_ring
      _ = _ := by rw [hU',mul_one]
  have hdd : d*d=d := by
    calc
      d*d = d*(star V.val*V.val)*d := by rw [hU',mul_one]
      _ = (d*star V.val)*(V.val*d) := by noncomm_ring
      _ = (star V.val*P)*(P*V.val) := by rw [hl,hr]
      _ = star V.val*(P*P)*V.val := by noncomm_ring
      _ = d := by rw [hp,hl,mul_assoc,hU',mul_one]
  have hd : ∀ i, (hh.eigenvalues i:ℂ)=0 ∨ (hh.eigenvalues i:ℂ)=1 := by
    intro i
    have h := congrFun (congrFun hdd i) i
    change (d*d) i i=d i i at h
    rw [show d*d=diagonal (fun j => (hh.eigenvalues j:ℂ)*(hh.eigenvalues j:ℂ)) by
      exact diagonal_mul_diagonal _ _] at h
    simp only [d,diagonal_apply_eq] at h
    exact (mul_eq_zero.mp (show (hh.eigenvalues i:ℂ)*((hh.eigenvalues i:ℂ)-1)=0
      by linear_combination h)).imp id (fun h => sub_eq_zero.mp h)
  let z : ℂ := ((Real.pi/2:ℝ):ℂ)*I
  have hz : Complex.exp z=I := by
    dsimp [z]
    push_cast
    exact Complex.exp_pi_div_two_mul_I
  have hdiag : 1+(I-1) • d =
      diagonal (fun i => 1+(I-1)*(hh.eigenvalues i:ℂ)) := by
    ext i j
    by_cases h : i=j <;> simp [d,h]
  have e : phaseW P=V.val*(1+(I-1) • d)*star V.val := by
    unfold phaseW
    rw [mul_add,add_mul,mul_one,hU,mul_smul_comm,smul_mul_assoc,← hs]
  rw [e,hdiag,det_mul,det_mul,det_diagonal,mul_right_comm,← det_mul,hU,det_one,one_mul]
  change (∏ i, (1+(I-1)*(hh.eigenvalues i:ℂ))) = Complex.exp (z*trace P)
  rw [hh.trace_eq_sum_eigenvalues,Finset.mul_sum,Complex.exp_sum]
  apply Finset.prod_congr rfl
  intro i _
  rcases hd i with hi|hi <;> simp [hi,hz]

end
end DoubledMassNativePhase
end TargetCenteredSusceptibility

#print axioms TargetCenteredSusceptibility.DoubledMassNativePhase.phaseW
#print axioms TargetCenteredSusceptibility.DoubledMassNativePhase.phaseW_sq
#print axioms TargetCenteredSusceptibility.DoubledMassNativePhase.phaseW_congr
#print axioms TargetCenteredSusceptibility.DoubledMassNativePhase.phaseW_det
