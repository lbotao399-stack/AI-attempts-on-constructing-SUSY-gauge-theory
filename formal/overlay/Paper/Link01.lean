import Paper.Step01
import YM.CF.Matter.Rep

/-! # The matter representation of the construction is the adjoint

The construction writes the adjoint as the symmetric square of the doublet, in the basis
`e₀e₀, √2 e₀e₁, e₁e₁`. -/
set_option autoImplicit false
namespace Paper
open Matrix YM.CF YM.CF.SU

/-- The change of basis: column `b` contains the coordinates of `σ_b ε`. -/
noncomputable def basis : Matrix Sheet (Fin 3) ℂ :=
  !![-(1/2)*rt,(Complex.I/2)*rt,0;0,0,1;(1/2)*rt,(Complex.I/2)*rt,0]
theorem basis_unitary : basisᴴ*basis=1 := by
  have r : (starRingEnd ℂ) rt=rt := rt_star
  have q := rt_sq
  have t : (starRingEnd ℂ) 2=2 := Complex.conj_ofNat 2
  ext i j; fin_cases i <;> fin_cases j <;> simp [basis,Matrix.mul_apply,Fin.sum_univ_three,r,t]
  · linear_combination (1/2:ℂ)*q
  · linear_combination (-Complex.I^2/2)*q-Complex.I_sq
/-- The matter field of the construction transforms in the adjoint representation. -/
theorem matter_is_adjoint (g : E) (h : fund g ∈ SU2) : each (fund g)*basis=basis*adjoint ⟨fund g,h⟩ := by
  have q := rt_sq
  have q' : rt^2=2 := by rw [sq]; exact q
  have m := (mem_specialUnitaryGroup_iff.mp h)
  have a := m.2; rw [det_fin_two] at a
  have b := mem_unitaryGroup_iff'.mp m.1
  generalize fund g=A at *
  have adj : star A=!![A 1 1,-A 0 1;-A 1 0,A 0 0] := by
    have c : star A=A.adjugate := by
      have d : A*A.adjugate=1 := by rw [mul_adjugate,m.2,one_smul]
      calc star A=star A*(A*A.adjugate) := by rw [d,mul_one]
        _=A.adjugate := by rw [← mul_assoc,b,one_mul]
    rw [c,adjugate_fin_two]
  have i3 : Complex.I^3+Complex.I=0 := by rw [pow_succ,Complex.I_sq]; ring
  ext i j
  simp only [adjoint,adj]
  fin_cases i <;> fin_cases j <;>
    simp [basis,each,pauli,Matrix.mul_apply,Fin.sum_univ_three,Fin.sum_univ_two,trace_fin_two] <;> ring_nf <;> (try simp only [Complex.I_sq,q']) <;>
    first | (ring; done) | linear_combination a | linear_combination -a |
      linear_combination rt/4*(A 0 0^2+A 0 1^2+A 1 0^2+A 1 1^2)*i3 | linear_combination -(rt/4)*(A 0 0^2+A 0 1^2+A 1 0^2+A 1 1^2)*i3
end Paper
