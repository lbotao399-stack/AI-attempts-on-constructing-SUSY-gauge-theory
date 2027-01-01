import B7ActualOldDoubledQuadraticPhysicalAliasCovariance432
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Logic.Equiv.Fin.Basic

/-! Actual all sixteen physical Fourier aliases. The fine mode coordinate
q+n*k is the genuine quotient/remainder decomposition, not chosen weights. -/
noncomputable section
namespace B7ActualDoubledQuadratic
open scoped ComplexConjugate
open Complex
variable {n:ℕ} [NeZero n]

def fineModeIndex (q:Fin n) (k:Fin 2) : Fin (2*n) :=
  finProdFinEquiv (k,q)

theorem fineModeIndex_val (q:Fin n)(k:Fin 2):
    (fineModeIndex q k).val=q.val+n*k.val:=rfl

def allFineAliases : (Fin 4→Fin 2) × (Fin 4→Fin n) ≃ (Fin 4→Fin (2*n)) :=
  {toFun := fun f a=>fineModeIndex (f.2 a) (f.1 a)
   invFun := fun f=>(fun a=>(finProdFinEquiv.symm (f a)).1,
                    fun a=>(finProdFinEquiv.symm (f a)).2)
   left_inv := by intro f; ext a <;> simp [fineModeIndex]
   right_inv := by
     intro f
     funext a
     exact finProdFinEquiv.apply_symm_apply (f a)}

def fourierPhase {m:ℕ} (q:Fin m) : ℂ :=
  Complex.exp ((2*(Real.pi:ℂ)*Complex.I)*(q.val:ℂ)/(m:ℂ))

theorem fourier_root {m:ℕ} [NeZero m] (q:Fin m) :
    fourierPhase q ^ m=1 := by
  unfold fourierPhase
  rw [←Complex.exp_nat_mul]
  rw [show (m:ℂ)*(2*(Real.pi:ℂ)*Complex.I*(q.val:ℂ)/(m:ℂ))=
      (q.val:ℂ)*(2*(Real.pi:ℂ)*Complex.I) by
    have hm:(m:ℂ)≠0:=by exact_mod_cast (NeZero.ne m)
    field_simp]
  exact Complex.exp_nat_mul_two_pi_mul_I q.val

theorem alias_square (q:Fin n)(k:Fin 2):
    (fourierPhase (fineModeIndex q k))^2=fourierPhase q:=by
  unfold fourierPhase
  rw [←Complex.exp_nat_mul]
  simp only [fineModeIndex_val,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  rw [show (2:ℂ)*(2*(Real.pi:ℂ)*Complex.I*((q.val:ℂ)+(n:ℂ)*(k.val:ℂ))/(2*(n:ℂ)))=
    2*(Real.pi:ℂ)*Complex.I*(q.val:ℂ)/(n:ℂ)+(k.val:ℂ)*(2*(Real.pi:ℂ)*Complex.I) by
    have hn:(n:ℂ)≠0:=by exact_mod_cast (NeZero.ne n)
    field_simp]
  rw [Complex.exp_add,Complex.exp_nat_mul_two_pi_mul_I,mul_one]

end B7ActualDoubledQuadratic
