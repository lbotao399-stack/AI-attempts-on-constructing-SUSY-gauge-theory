import ActualSupportLocalTurn
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! Owner Paper.Vary's Pauli subgroup convention, narrowed to the
one marked fine link. The literal matrix is exp(i t sigma_a), not a
different half-angle or unnormalized coordinate. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace Step18Aux.LocalHeat.Arc
open Paper Matrix Complex
open scoped Matrix.Norms.L2Operator Topology
variable {m:Type*} [Fintype m] [DecidableEq m]

theorem pauli_square (a:Fin 3) : Paper.pauli a*Paper.pauli a=1 := by
  ext i j
  fin_cases a <;> fin_cases i <;> fin_cases j <;>
    simp [Paper.pauli,Matrix.mul_apply,Fin.sum_univ_two]

theorem pauli_self (a:Fin 3) : star (Paper.pauli a)=Paper.pauli a := by
  ext i j
  fin_cases a <;> fin_cases i <;> fin_cases j <;> simp [Paper.pauli]

def arcMatrix (a:Fin 3) (t:ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (Real.cos t:ℂ)•1 + (Complex.I*(Real.sin t:ℂ))•Paper.pauli a

theorem arcMatrix_unitary (a:Fin 3) (t:ℝ) :
    arcMatrix a t∈unitaryGroup (Fin 2) ℂ := by
  apply mem_unitaryGroup_iff.mpr
  have h : (Real.cos t:ℂ)^2+(Real.sin t:ℂ)^2=1 := by exact_mod_cast Real.cos_sq_add_sin_sq t
  unfold arcMatrix
  rw [star_add,StarModule.star_smul,StarModule.star_smul,star_one,pauli_self]
  simp only [mul_add,add_mul,smul_mul_assoc,mul_smul_comm,one_mul,mul_one,
    pauli_square,star_mul',Complex.star_def,Complex.conj_ofReal,Complex.conj_I]
  ext p q
  simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
  linear_combination ((1:Matrix (Fin 2) (Fin 2) ℂ) p q)*h -
    ((Real.sin t:ℂ)^2*(1:Matrix (Fin 2) (Fin 2) ℂ) p q)*Complex.I_sq

theorem arcMatrix_det (a:Fin 3) (t:ℝ) : (arcMatrix a t).det=1 := by
  have h : (Real.cos t:ℂ)^2+(Real.sin t:ℂ)^2=1 := by exact_mod_cast Real.cos_sq_add_sin_sq t
  fin_cases a <;> simp [arcMatrix,Paper.pauli,det_fin_two,-Complex.ofReal_cos,-Complex.ofReal_sin] <;>
    first | linear_combination h-(Real.sin t:ℂ)^2*Complex.I_sq
          | linear_combination h+(Real.sin t:ℂ)^2*(Complex.I^2-1)*Complex.I_sq

/-- The same cos/sin matrix as Paper.Vary.arc. -/
def markArc (a:Fin 3) (t:ℝ) : SU2 :=
  ⟨arcMatrix a t,mem_specialUnitaryGroup_iff.mpr ⟨arcMatrix_unitary a t,arcMatrix_det a t⟩⟩

theorem markArc_zero (a:Fin 3) : markArc a 0=1 :=
  Subtype.ext (by simp [markArc,arcMatrix])

theorem markArc_continuous (a:Fin 3) : Continuous (markArc a) := by
  unfold markArc
  refine Continuous.subtype_mk ?_ _
  unfold arcMatrix
  fun_prop

theorem markArc_entry_deriv (a:Fin 3) (p q:Fin 2) :
    HasDerivAt (fun t=>(markArc a t).val p q) (Complex.I*Paper.pauli a p q) 0 := by
  have hcos : HasDerivAt (fun t:ℝ=>(Real.cos t:ℂ)) 0 0 := by simpa using (Real.hasDerivAt_cos 0).ofReal_comp
  have hsin : HasDerivAt (fun t:ℝ=>(Real.sin t:ℂ)) 1 0 := by simpa using (Real.hasDerivAt_sin 0).ofReal_comp
  have h := (hcos.mul_const ((1:Matrix (Fin 2) (Fin 2) ℂ) p q)).fun_add
    ((hsin.const_mul Complex.I).mul_const (Paper.pauli a p q))
  simpa [markArc,arcMatrix] using h

/-- Finite entries give the derivative in the actual operator norm.
This is the elementary matrix-coordinate argument used in Paper.Smooth. -/
theorem matrix_deriv_at_zero {F:ℝ→Matrix m m ℂ} {F':Matrix m m ℂ}
    (h:∀ p q,HasDerivAt (fun t=>F t p q) (F' p q) 0) : HasDerivAt F F' 0 := by
  have he : F=(fun t=>∑ p,∑ q,F t p q • Matrix.single p q (1:ℂ)) := by
    funext t
    conv_lhs => rw [matrix_eq_sum_single (F t)]
    simp
  have he' : F'=∑ p,∑ q,F' p q • Matrix.single p q (1:ℂ) := by
    conv_lhs => rw [matrix_eq_sum_single F']
    simp
  rw [he,he']
  exact HasDerivAt.fun_sum fun p _=>HasDerivAt.fun_sum fun q _=>(h p q).smul_const _

/-- The exact infinitesimal adjoint color direction is ad(i sigma_a).
No factor of two is silently discarded from the double-cover lift. -/
def adjointDirection (a:Fin 3) : Matrix (Fin 3) (Fin 3) ℂ :=
  Paper.ad (Complex.I•Paper.pauli a)

theorem adjoint_markArc_deriv (a:Fin 3) :
    HasDerivAt (fun t=>Paper.adjoint (markArc a t)) (adjointDirection a) 0 := by
  apply matrix_deriv_at_zero
  intro p q
  exact Paper.adjoint_deriv (markArc_zero a) (fun i j=>by simpa using markArc_entry_deriv a i j) p q

#print axioms arcMatrix_unitary
#print axioms arcMatrix_det
#print axioms markArc_entry_deriv
#print axioms adjoint_markArc_deriv
end Step18Aux.LocalHeat.Arc
