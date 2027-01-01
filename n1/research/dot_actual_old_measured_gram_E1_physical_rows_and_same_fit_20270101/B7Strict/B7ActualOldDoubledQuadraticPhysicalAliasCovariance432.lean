import B7ActualOldNativeDoubledQuadraticAliasMode432
import B7ActualOldDoubledQuadraticAliasCovariance432
import Mathlib.Data.Complex.Basic

/-! Literal normalized two-hop Fourier transfer and the projected covariance
of all sixteen actual fine aliases per nonzero retained mode. -/
noncomputable section
namespace B7ActualDoubledQuadratic
open Matrix
open scoped Matrix BigOperators ComplexConjugate
abbrev Alias := Fin 4→Fin 2
abbrev ColorDirection := Fin 4

def pairDiagonal (u:ColorDirection→ℂ) : Matrix ColorDirection ColorDirection ℂ :=
  Matrix.diagonal (fun a=>1+u a)

def actualAliasBlock (u:Alias→ColorDirection→ℂ)
    (P:Matrix ColorDirection ColorDirection ℂ) (k:Alias) :=
  (originPhase (u k)/4) • (P*pairDiagonal (u k))

theorem normalized_volume_factor (n:ℕ) (hn:0<n) :
    (1:ℝ)/(2*(n:ℝ))^2 = (1/4)*(1/(n:ℝ)^2) := by
  have hh:(n:ℝ)≠0:=by exact_mod_cast (Nat.ne_of_gt hn)
  field_simp
  ring

theorem pair_grad_entry (u:ColorDirection→ℂ) (a:ColorDirection) :
    (pairDiagonal u *ᵥ grad u) a=grad (sqPhase u) a := by
  simpa [pairDiagonal,Matrix.mulVec,dotProduct,Matrix.diagonal_apply,ite_mul]
    using same_gradient u a

theorem originPhase_unit (u:ColorDirection→ℂ)
    (hu:∀a,u a*conj (u a)=1) :
    originPhase u*conj (originPhase u)=1 := by
  unfold originPhase
  simp only [map_mul]
  calc
    _=(u 0*conj (u 0))*(u 1*conj (u 1))*(u 2*conj (u 2))*(u 3*conj (u 3)) := by ring
    _=1:=by simp [hu]

theorem actual_block_cov (u:Alias→ColorDirection→ℂ)
    (P:Matrix ColorDirection ColorDirection ℂ)
    (C:Alias→Matrix ColorDirection ColorDirection ℂ)
    (hu:∀k a,u k a*conj (u k a)=1) (k:Alias):
    actualAliasBlock u P k*C k*(actualAliasBlock u P k).conjTranspose
     = (1/16:ℂ) • (P*pairDiagonal (u k)*C k*(P*pairDiagonal (u k)).conjTranspose) := by
  have hh:=originPhase_unit (u k) (hu k)
  unfold actualAliasBlock
  rw [Matrix.conjTranspose_smul,Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_smul,smul_smul]
  congr 1
  simp only [star_div₀,star_ofNat]
  rw [div_mul_div_comm]
  rw [show originPhase (u k)*star (originPhase (u k))=1 from hh]
  norm_num

theorem actual_alias_covariance (u:Alias→ColorDirection→ℂ)
    (P:Matrix ColorDirection ColorDirection ℂ)
    (C:Alias→Matrix ColorDirection ColorDirection ℂ)
    (hu:∀k a,u k a*conj (u k a)=1) :
    blockMap (actualAliasBlock u P)*blockCov C*(blockMap (actualAliasBlock u P)).conjTranspose =
      (1/16:ℂ) • ∑ k, P*pairDiagonal (u k)*C k*(P*pairDiagonal (u k)).conjTranspose := by
  rw [covariance_push,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro k _
  exact actual_block_cov u P C hu k

end B7ActualDoubledQuadratic
