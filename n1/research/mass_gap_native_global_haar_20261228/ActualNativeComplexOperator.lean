import XuGap.ActualNativeComplexFilled
import XuGap.ActualNativePrincipalFill
namespace XuGap.ActualNativeComplexOperator
noncomputable section
open Complex
open scoped BigOperators
open XuGap.MagneticSpin947 XuGap.NativeSmoothBandSpin947
open XuGap.NativeSmoothBandFilled947 XuGap.NativeSmoothBandNonprincipal947
open XuGap.NativeActualSmoothBand947 XuGap.ActualNativeComplexFilled
open XuGap.ActualNativePrincipalFill

def regVector (k:ℕ) (p:Fin 4→ℂ):Fin 4→ℂ:=
  fun i=>pAmp k p*pSine k p i+pDen k p*npVector k p i

theorem regVector_real (k:ℕ) (p:Fin 4→ℝ) (i:Fin 4):
    regVector k (fun i=>(p i:ℂ)) i=(regularVector k p i:ℂ):=by
  unfold regVector regularVector
  simp_rw [pAmp_real,pSine_real,pDen_real,npVector_real]
  simp [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Complex.ofReal_add,Complex.ofReal_mul]

def complexSlash (u:Fin 4→ℂ) (v:Spin):Spin:=
  ∑ i:Fin 4,u i • gamma i v

theorem complexSlash_real (u:Fin 4→ℝ) (v:Spin):
    complexSlash (fun i=>(u i:ℂ)) v=slashOn v u:=by
  rw [slashOn_apply,realSlash_apply]
  rfl

def filledApply (k:ℕ) (p:Fin 4→ℂ) (v:Spin):Spin :=
  (regScalar k p)⁻¹ • (pDen k p • v+Complex.I • complexSlash (regVector k p) v)

theorem filledApply_real (k:ℕ) (p:Fin 4→ℝ) (v:Spin) (hp:∀ i,|p i|≤Real.pi):
    filledApply k (fun i=>(p i:ℂ)) v=smoothBandOperator k p v:=by
  rw [←filledGraphApply_eq k v p hp]
  unfold filledApply filledGraphApply
  rw [regScalar_real,pDen_real]
  have he:regVector k (fun i=>(p i:ℂ))=fun i=>(regularVector k p i:ℂ):=funext (regVector_real k p)
  rw [he,complexSlash_real]
  change ((regularScalar k p:ℂ)⁻¹) •
      ((XuGap.NativeSmoothBandPrincipal947.principalDen k p:ℂ) • v+
        Complex.I • slashOn v (regularVector k p)) =
    (((regularScalar k p)⁻¹:ℝ):ℂ) •
      ((XuGap.NativeSmoothBandPrincipal947.principalDen k p:ℂ) • v+
        Complex.I • slashOn v (regularVector k p))
  rw [Complex.ofReal_inv]

theorem regScalar_eq_reg (k:ℕ) (p:Fin 4→ℂ):
    regScalar k p=reg (pDen k p) (pAmp k p) (pOther k p) (pSine k p) (npVector k p):=rfl

theorem pRational (k:ℕ) (p:Fin 4→ℂ) (h:∀ i,|(q0 k p i).im|≤
    XuGap.ActualNativeComplexWilson.uniformWidth):
    dot (pSine k p) (pSine k p)=pDen k p*pOther k p:=by
  open XuGap.ActualNativeComplexWilson XuGap.ActualNativeComplexCone in
  have hsq:=complexOmega_square (q0 k p) h
  unfold dot pSine pDen pOther
  simp_rw [mul_mul_mul_comm,←Finset.mul_sum]
  unfold denom
  have he : ((2*k+1:ℕ):ℂ)^2*∑ i:Fin 4,Complex.sin (q0 k p i)*Complex.sin (q0 k p i)=
      ((2*k+1:ℕ):ℂ)^2*((complexOmega (q0 k p))^2-(complexW (q0 k p))^2):=by
    rw [hsq]
    unfold complexQ
    simp_rw [pow_two]
    ring
  convert he using 1 <;> ring

/-- Exact equality with punctured graph in any overlap where D does not
vanish; hence the near-origin regular quotient can be glued without a
branch choice. -/
theorem regular_punctured (k:ℕ) (p:Fin 4→ℂ) (v:Spin)
    (hD:pDen k p≠0)
    (h:∀ i,|(q0 k p i).im|≤XuGap.ActualNativeComplexWilson.uniformWidth):
    let u:=fun i=>npVector k p i+pAmp k p*pSine k p i/pDen k p
    filledApply k p v=(1+dot u u)⁻¹ • (v+Complex.I • complexSlash u v):=by
  let u:=fun i=>npVector k p i+pAmp k p*pSine k p i/pDen k p
  have hh:regScalar k p=pDen k p*(1+dot u u):=by
    rw [regScalar_eq_reg]
    exact reg_rationalize _ _ _ _ _ hD (pRational k p h)
  have hv:regVector k p=fun i=>pDen k p*u i:=by
    funext i
    unfold regVector u
    field_simp [hD]
    ring
  change filledApply k p v=(1+dot u u)⁻¹ • (v+Complex.I • complexSlash u v)
  unfold filledApply
  rw [hh,hv]
  have he:complexSlash (fun i=>pDen k p*u i) v=pDen k p • complexSlash u v:=by
    unfold complexSlash
    simp_rw [mul_smul]
    rw [Finset.smul_sum]
  rw [he]
  have hI:Complex.I • (pDen k p • complexSlash u v)=pDen k p • (Complex.I • complexSlash u v):=by
    simp only [smul_smul,mul_comm]
  rw [hI,←smul_add,smul_smul,mul_inv_rev]
  congr 1
  rw [mul_assoc,inv_mul_cancel₀ hD,mul_one]

#print axioms XuGap.ActualNativeComplexOperator.regVector_real
#print axioms XuGap.ActualNativeComplexOperator.complexSlash_real
#print axioms XuGap.ActualNativeComplexOperator.filledApply_real
#print axioms XuGap.ActualNativeComplexOperator.regScalar_eq_reg
#print axioms XuGap.ActualNativeComplexOperator.pRational
#print axioms XuGap.ActualNativeComplexOperator.regular_punctured
end
end XuGap.ActualNativeComplexOperator
