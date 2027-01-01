import B7ActualOldDoubledQuadraticAliasIndex432
import B7ActualOldDoubledQuadraticTransverseInverse432
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-! Actual physical nonzero-mode Schur covariance with the concrete
six-plaquette Maxwell pseudo-inverse, exact sixteen aliases and odd-node transfer. -/
noncomputable section
namespace B7ActualDoubledQuadratic
open Matrix Complex
open scoped Matrix BigOperators ComplexConjugate
variable {n:ℕ} [NeZero n]

def modePhase (q:Fin 4→Fin n) : Fin 4→ℂ := fun a=>fourierPhase (q a)
def aliasPhase (q:Fin 4→Fin n)(k:Alias) : Fin 4→ℂ :=
  fun a=>fourierPhase (fineModeIndex (q a) (k a))

theorem actual_alias_square (q:Fin 4→Fin n)(k:Alias) :
    sqPhase (aliasPhase q k)=modePhase q := by
  funext a
  exact alias_square (q a) (k a)

theorem actual_fourier_unit {m:ℕ} [NeZero m](q:Fin m):
    fourierPhase q*conj (fourierPhase q)=1 := by
  rw [Complex.mul_conj,Complex.normSq_eq_norm_sq]
  have hh:‖fourierPhase q‖=1:=by
    unfold fourierPhase
    rw [Complex.norm_exp]
    simp [Complex.div_re,Complex.mul_re,Complex.mul_im]
  rw [hh,one_pow,Complex.ofReal_one]

def transverseMatrix (d:Fin 4→ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  fun i j=>(if i=j then 1 else 0)-d i*conj (d j)/(sqLength d:ℂ)

def maxwellInvMatrix (d:Fin 4→ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  ((sqLength d:ℂ)⁻¹) • transverseMatrix d

theorem transverse_matrix_vec (d v:Fin 4→ℂ) :
    transverseMatrix d *ᵥ v=transverse d v := by
  funext i
  simp only [transverseMatrix,Matrix.mulVec,dotProduct,transverse,sub_mul,Finset.sum_sub_distrib,
    ite_mul,one_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,if_true,hermitianPair]
  congr 1
  simp only [div_eq_mul_inv,Finset.sum_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem maxwell_inverse_matrix_vec (d v:Fin 4→ℂ) :
    maxwellInvMatrix d *ᵥ v=maxwellInv d v := by
  rw [maxwellInvMatrix,Matrix.smul_mulVec,transverse_matrix_vec]
  funext a
  simp [maxwellInv,div_eq_mul_inv,mul_comm]

def actualCoarseProjector (q:Fin 4→Fin n) := transverseMatrix (grad (modePhase q))
def actualFineInverse (q:Fin 4→Fin n)(k:Alias) := maxwellInvMatrix (grad (aliasPhase q k))
def actualCoarseTransfer (q:Fin 4→Fin n) := actualAliasBlock (aliasPhase q) (actualCoarseProjector q)

theorem actual_physical_schur_covariance (q:Fin 4→Fin n):
    blockMap (actualCoarseTransfer q)*blockCov (actualFineInverse q)*
      (blockMap (actualCoarseTransfer q)).conjTranspose =
      (1/16:ℂ) • ∑ k:Alias, actualCoarseProjector q*pairDiagonal (aliasPhase q k)*
      actualFineInverse q k*(actualCoarseProjector q*pairDiagonal (aliasPhase q k)).conjTranspose := by
  exact actual_alias_covariance _ _ _ (fun k a=>actual_fourier_unit _)

theorem actual_alias_quotient (q:Fin 4→Fin n)(k:Alias):
    pairDiagonal (aliasPhase q k) *ᵥ grad (aliasPhase q k)=grad (modePhase q) := by
  funext a
  rw [pair_grad_entry,actual_alias_square]

theorem fourier_one_iff {m:ℕ} [NeZero m](q:Fin m) :
    fourierPhase q=1 ↔ q.val=0 := by
  rw [fourierPhase,Complex.exp_two_pi_mul_I_mul_div_eq_one_iff (NeZero.ne m)]
  constructor
  · intro h
    exact Nat.eq_zero_of_dvd_of_lt h q.isLt
  · intro h
    simp [h]

theorem nonzero_coarse_gradient (q:Fin 4→Fin n)(hq:∃a,(q a).val≠0) :
    ∃a,grad (modePhase q) a≠0 := by
  obtain ⟨a,ha⟩:=hq
  refine ⟨a,?_⟩
  intro h
  exact ha ((fourier_one_iff (q a)).mp (sub_eq_zero.mp h))

theorem nonzero_fine_gradient (q:Fin 4→Fin n)(k:Alias)
    (hq:∃a,(q a).val≠0):
    ∃a,grad (aliasPhase q k) a≠0 := by
  obtain ⟨a,ha⟩:=nonzero_coarse_gradient q hq
  refine ⟨a,?_⟩
  intro h
  apply ha
  rw [←actual_alias_square q k,←same_gradient,h,mul_zero]

theorem physical_alias_inverse_on_nonzero (q:Fin 4→Fin n)(k:Alias)(v:Fin 4→ℂ)
    (hq:∃a,(q a).val≠0):
    maxwell (grad (aliasPhase q k)) (actualFineInverse q k *ᵥ v) =
      transverse (grad (aliasPhase q k)) v := by
  rw [actualFineInverse,maxwell_inverse_matrix_vec]
  exact maxwell_inv_proj _ _ (nonzero_fine_gradient q k hq)

end B7ActualDoubledQuadratic
