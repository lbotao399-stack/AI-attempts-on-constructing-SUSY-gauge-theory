import XuGap.ActualNativeComplexAliasSum
import XuGap.NativeSmoothBandFilled947
namespace XuGap.ActualNativeComplexFilled
noncomputable section
open Complex
open scoped BigOperators
open XuGap.ActualNativeComplexAlias XuGap.ActualNativeComplexAliasSum
open XuGap.ActualNativeComplexWilson XuGap.ActualNativeComplexCone
open XuGap.NativeSmoothBandDirichlet947 XuGap.NativeSmoothBandRegular947
open XuGap.NativeSmoothBandPrincipal947 XuGap.NativeSmoothBandNonprincipal947
open XuGap.NativeSmoothBandFilled947 XuGap.NativeSmoothBandRealDenom947
open XuGap.NativeSmoothBandAlias947 XuGap.NativeSmoothBandAliasSum947
open XuGap.NativeOverlapGradientSymbol947 XuGap.NativeActualSmoothBand947

theorem dirichlet_real (k:ℕ) (q:ℝ):
    complexDirichletBox k (q:ℂ)=(dirichletBox k q:ℂ):=by
  unfold complexDirichletBox dirichletBox
  push_cast
  simp [←Complex.ofReal_cos]

theorem complexBox_real (k:ℕ) (p:Fin 4→ℝ):
    complexBox k (fun i=>(p i:ℂ))=(analyticBoxProduct k p:ℂ):=by
  unfold complexBox analyticBoxProduct
  push_cast
  apply Finset.prod_congr rfl
  intro i _
  exact dirichlet_real k (p i)

theorem complexAliasArg_real (M:ℕ) (p:Fin 4→ℝ) (r:Alias):
    complexAliasArg M (fun i=>(p i:ℂ)) r
      =fun i=>(aliasArg M p r i:ℂ):=by
  funext i
  unfold complexAliasArg aliasArg
  push_cast
  rfl

theorem complexDenom_real (q:Fin 4→ℝ):
    denom (fun i=>(q i:ℂ))=(wilsonOmega q+wilsonW q:ℝ):=by
  unfold denom
  rw [complexOmega_real]
  simp [complexW,wilsonW,wilsonT,wilsonZ,Complex.ofReal_sum]

def q0 (k:ℕ) (p:Fin 4→ℂ) : Fin 4→ℂ:=complexAliasArg (2*k+1) p 0
def pDen (k:ℕ) (p:Fin 4→ℂ):ℂ:=((2*k+1:ℕ):ℂ)^2*denom (q0 k p)
def pAmp (k:ℕ) (p:Fin 4→ℂ):ℂ:=complexBox k (q0 k p)^8
def pOther (k:ℕ) (p:Fin 4→ℂ):ℂ:=complexOmega (q0 k p)-complexW (q0 k p)
def pSine (k:ℕ) (p:Fin 4→ℂ):Fin 4→ℂ:=fun i=>((2*k+1:ℕ):ℂ)*Complex.sin (q0 k p i)

def npVector (k:ℕ) (p:Fin 4→ℂ):Fin 4→ℂ:=
  fun i=>∑ r∈(centeredAliases k).erase 0,
    complexBox k (complexAliasArg (2*k+1) p r)^8 *
    (((2*k+1:ℕ):ℂ)⁻¹*Complex.sin (complexAliasArg (2*k+1) p r i) /
      denom (complexAliasArg (2*k+1) p r))

theorem pDen_real (k:ℕ) (p:Fin 4→ℝ):
    pDen k (fun i=>(p i:ℂ))=(principalDen k p:ℂ):=by
  unfold pDen q0 principalDen width principalQ
  rw [complexAliasArg_real,complexDenom_real]
  push_cast
  rfl

theorem pAmp_real (k:ℕ) (p:Fin 4→ℝ):
    pAmp k (fun i=>(p i:ℂ))=(principalAmp k p:ℂ):=by
  unfold pAmp q0 principalAmp principalQ
  rw [complexAliasArg_real,complexBox_real]
  push_cast
  rfl

theorem pOther_real (k:ℕ) (p:Fin 4→ℝ):
    pOther k (fun i=>(p i:ℂ))=(principalOther k p:ℂ):=by
  unfold pOther q0 principalOther principalQ
  rw [complexAliasArg_real,complexOmega_real]
  simp [complexW,wilsonW,wilsonT,wilsonZ,Complex.ofReal_sum]

theorem pSine_real (k:ℕ) (p:Fin 4→ℝ) (i:Fin 4):
    pSine k (fun i=>(p i:ℂ)) i=(scaledSine k p i:ℂ):=by
  unfold pSine q0 scaledSine principalQ width
  rw [complexAliasArg_real]
  push_cast
  simp [←Complex.ofReal_sin]

theorem npVector_real (k:ℕ) (p:Fin 4→ℝ) (i:Fin 4):
    npVector k (fun i=>(p i:ℂ)) i=(nonprincipalVector k p i:ℂ):=by
  unfold npVector nonprincipalVector
  push_cast
  apply Finset.sum_congr rfl
  intro r _
  unfold analyticAliasTerm width
  rw [complexAliasArg_real,complexBox_real,complexDenom_real]
  push_cast
  simp [←Complex.ofReal_sin]
  ring

def regScalar (k:ℕ) (p:Fin 4→ℂ):ℂ:=
  pDen k p*(1+∑ i:Fin 4,npVector k p i*npVector k p i)+
    2*pAmp k p*(∑ i:Fin 4,pSine k p i*npVector k p i)+(pAmp k p)^2*pOther k p

theorem regScalar_real (k:ℕ) (p:Fin 4→ℝ):
    regScalar k (fun i=>(p i:ℂ))=(regularScalar k p:ℂ):=by
  unfold regScalar regularScalar dotProd XuGap.NativeSmoothBandSpin947.realGraphSize
  simp_rw [pDen_real,pAmp_real,pOther_real,pSine_real,npVector_real]
  push_cast
  simp [pow_two]

theorem npVector_bound (k:ℕ) (p:Fin 4→ℂ)
    (hp:∀ i,|(p i).re|≤Real.pi)
    (hi:∀ i,|(p i).im|≤Real.pi*coneWidth) (i:Fin 4):
    ‖npVector k p i‖≤boxB^32*(4*Real.exp 1*Real.pi)*axisSum^4:=by
  unfold npVector
  have hm : 0 < ((2*k+1:ℕ):ℝ):=by positivity
  have h:=complex_nonprincipal_sum_bound k p ((centeredAliases k).erase 0)
      (((2*k+1:ℕ):ℝ))⁻¹ (by positivity)
      (by rw [mul_inv_cancel₀ hm.ne']; norm_num) hp hi
      (fun r hr=>⟨Finset.ne_of_mem_erase hr,
        centeredAliases_arg k (fun i=>(p i).re) hp r (Finset.mem_of_mem_erase hr)⟩) i
  push_cast at h ⊢
  exact h

#print axioms XuGap.ActualNativeComplexFilled.dirichlet_real
#print axioms XuGap.ActualNativeComplexFilled.complexBox_real
#print axioms XuGap.ActualNativeComplexFilled.complexAliasArg_real
#print axioms XuGap.ActualNativeComplexFilled.complexDenom_real
#print axioms XuGap.ActualNativeComplexFilled.pDen_real
#print axioms XuGap.ActualNativeComplexFilled.pAmp_real
#print axioms XuGap.ActualNativeComplexFilled.pOther_real
#print axioms XuGap.ActualNativeComplexFilled.pSine_real
#print axioms XuGap.ActualNativeComplexFilled.npVector_real
#print axioms XuGap.ActualNativeComplexFilled.regScalar_real
#print axioms XuGap.ActualNativeComplexFilled.npVector_bound
end
end XuGap.ActualNativeComplexFilled
