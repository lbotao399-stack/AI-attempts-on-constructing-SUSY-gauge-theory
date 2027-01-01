import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import YM.CF.Operator.Basic
/-! Exact finite real functional calculus on any actual eigenvector,
not necessarily a chosen eigenvector of Mathlib's canonical basis.
This permits the separate quaternionic paired basis to diagonalize
the same CFC operator. -/
namespace Paper
open YM YM.CF Matrix
noncomputable section
set_option maxHeartbeats 2200000
variable {n:Type*}[Fintype n][DecidableEq n]
theorem actualPortHermitianCFCEigen432(H:Op n)(hH:H.IsHermitian)(f:ℝ→ℝ)
    (lam:ℝ)(x:n→ℂ)(hx:H *ᵥ x=(lam:ℂ) • x):
    cfc f H *ᵥ x=(f lam:ℂ) • x:=by
  let U:=hH.eigenvectorUnitary
  let A:Op n:=Matrix.diagonal (fun i=>(hH.eigenvalues i:ℂ))
  let B:Op n:=Matrix.diagonal (fun i=>(f (hH.eigenvalues i):ℂ))
  let v:n→ℂ:=star U.val *ᵥ x
  have hspec:H=U.val*A*star U.val:=by
    simpa [U,A,Unitary.conjStarAlgAut_apply,Function.comp_def] using hH.spectral_theorem
  have hu:star U.val*U.val=1:=U.property.1
  have hv:U.val*star U.val=1:=U.property.2
  have hconj:star U.val*H=A*star U.val:=by
    rw [hspec,←mul_assoc,←mul_assoc,hu,one_mul]
  have hd:A *ᵥ v=(lam:ℂ) • v:=by
    calc
      A *ᵥ v=(A*star U.val)*ᵥ x:=by simp [v,Matrix.mulVec_mulVec]
      _=(star U.val*H)*ᵥ x:=by rw [hconj]
      _=star U.val *ᵥ (H *ᵥ x):=by rw [Matrix.mulVec_mulVec]
      _=(lam:ℂ)•v:=by rw [hx,Matrix.mulVec_smul]
  have hfd:B *ᵥ v=(f lam:ℂ) • v:=by
    ext i
    have hh:=congrFun hd i
    change (A *ᵥ v) i=_ at hh
    simp only [A,B,Matrix.mulVec_diagonal,Pi.smul_apply,smul_eq_mul] at hh ⊢
    by_cases h0:v i=0
    · simp [h0]
    · have he:(hH.eigenvalues i:ℂ)=(lam:ℂ):=mul_right_cancel₀ h0 hh
      have he':hH.eigenvalues i=lam:=by exact_mod_cast he
      rw [he']
  have hcfc:cfc f H=U.val*B*star U.val:=by
    rw [Matrix.IsHermitian.cfc_eq hH f,Matrix.IsHermitian.cfc,Unitary.conjStarAlgAut_apply]
    rfl
  calc
    cfc f H *ᵥ x=U.val *ᵥ (B *ᵥ v):=by rw [hcfc];simp [v,Matrix.mulVec_mulVec,mul_assoc]
    _=(f lam:ℂ) • (U.val *ᵥ v):=by rw [hfd,Matrix.mulVec_smul]
    _=(f lam:ℂ) • x:=by
      have hvx:U.val *ᵥ v=x:=by
        change U.val *ᵥ (star U.val *ᵥ x)=x
        rw [Matrix.mulVec_mulVec,hv,Matrix.one_mulVec]
      rw [hvx]
end
end Paper
#print axioms Paper.actualPortHermitianCFCEigen432
