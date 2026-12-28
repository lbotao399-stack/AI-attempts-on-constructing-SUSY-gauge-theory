import XuGap.NativeSmoothBandNonprincipal947
namespace XuGap.NativeSmoothBandFilled947
noncomputable section
open scoped BigOperators
open Real Finset XuGap.NativeSmoothBandNonprincipal947 XuGap.NativeSmoothBandPrincipal947
open XuGap.NativeSmoothBandSpin947 XuGap.NativeActualSmoothBand947 XuGap.NativeSmoothBandRealDenom947
open XuGap.MagneticSpin947

def dotProd (a b:Momentum):ℝ :=∑ i:Fin 4,a i*b i

def regularScalar (k:ℕ) (p:Momentum):ℝ :=
  principalDen k p * (1+realGraphSize (nonprincipalVector k p)) +
    2*principalAmp k p*dotProd (scaledSine k p) (nonprincipalVector k p)+
    (principalAmp k p)^2*principalOther k p

theorem regularScalar_zero (k:ℕ):regularScalar k 0=2:=by
  simp [regularScalar,principalDen_value,principalAmp_value,scaledSine_value,principalOther_value,dotProd]

theorem regularScalar_relation (k:ℕ) (p:Momentum) (hp:∀ i,|p i|≤Real.pi) (hz:p≠0):
    regularScalar k p=principalDen k p*(1+realGraphSize (smoothBandWidth k p)) := by
  let D:=principalDen k p
  let A:=principalAmp k p
  let d:=scaledSine k p
  let u:=nonprincipalVector k p
  let B:=principalOther k p
  have hD:D≠0:=(principalDen_positive k p hp hz).ne'
  have hR : ∑ i:Fin 4,(d i)^2=D*B:=principal_rationalize k p
  have hG (i:Fin 4) : smoothBandWidth k p i=(A*d i+D*u i)/D := by
    rw [graphVector_split k p hp hz]
    unfold regularVector
    simp [D,A,d,u,div_eq_mul_inv,mul_comm,smul_eq_mul]
  have hS : (∑ i:Fin 4,(smoothBandWidth k p i)^2)=
      (A^2*(∑ i:Fin 4,(d i)^2)+2*A*D*(∑ i:Fin 4,d i*u i)+D^2*(∑ i:Fin 4,(u i)^2))/D^2:=by
    simp_rw [hG,div_pow]
    rw [←Finset.sum_div]
    congr 1
    have hh (i:Fin 4):(A*d i+D*u i)^2=A^2*(d i)^2+2*A*D*(d i*u i)+D^2*(u i)^2:=by ring
    simp_rw [hh,Finset.sum_add_distrib,←Finset.mul_sum]
  unfold regularScalar realGraphSize dotProd
  change D*(1+∑ i:Fin 4,(u i)^2)+2*A*(∑ i:Fin 4,d i*u i)+A^2*B =
    D*(1+∑ i:Fin 4,(smoothBandWidth k p i)^2)
  rw [hS,hR]
  field_simp [hD]
  ring

theorem regularScalar_nonzero (k:ℕ) (p:Momentum) (hp:∀ i,|p i|≤Real.pi) (hz:p≠0):
    regularScalar k p≠0:=by
  rw [regularScalar_relation k p hp hz]
  apply mul_ne_zero (principalDen_positive k p hp hz).ne'
  have h:0≤realGraphSize (smoothBandWidth k p):=Finset.sum_nonneg (fun _ _=>sq_nonneg _)
  linarith

theorem graphEnergy_regular (k:ℕ) (p:Momentum) (hp:∀ i,|p i|≤Real.pi) (hz:p≠0) :
    graphEnergy (smoothBandWidth k p)=principalDen k p/regularScalar k p:=by
  rw [regularScalar_relation k p hp hz]
  unfold graphEnergy
  have hh:1+realGraphSize (smoothBandWidth k p)≠0:=by
    have h0:0≤realGraphSize (smoothBandWidth k p):=Finset.sum_nonneg (fun _ _=>sq_nonneg _)
    linarith
  field_simp [(principalDen_positive k p hp hz).ne',hh]

/-- A genuine real-linear map in the momentum argument with a fixed
spinor: exactly the Clifford slash from the original band. -/
def slashOn (v:Spin):Momentum→L[ℝ]Spin :=
  ∑ i:Fin 4,(ContinuousLinearMap.proj i : Momentum→L[ℝ]ℝ).smulRight (gamma i v)

theorem slashOn_apply (v:Spin) (p:Momentum):slashOn v p=realSlash p v:=by
  rw [realSlash_apply]
  unfold slashOn
  simp [Complex.real_smul]

def spinI : Spin→L[ℝ]Spin :=
  ((Complex.I • ContinuousLinearMap.id ℂ Spin)).restrictScalars ℝ

def filledGraphApply (k:ℕ) (v:Spin) (p:Momentum):Spin :=
  (regularScalar k p)⁻¹ • (principalDen k p • v+spinI (slashOn v (regularVector k p)))

theorem filledGraphApply_eq (k:ℕ) (v:Spin) (p:Momentum) (hp:∀ i,|p i|≤Real.pi):
    filledGraphApply k v p=smoothBandOperator k p v:=by
  by_cases hz:p=0
  · subst p
    simp [filledGraphApply,regularScalar_zero,regularVector_zero,principalDen_value,smoothBandOperator]
  · unfold filledGraphApply smoothBandOperator
    rw [if_neg hz]
    unfold graphOverlap
    rw [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,ContinuousLinearMap.smul_apply,ContinuousLinearMap.id_apply,
      graphEnergy_regular k p hp hz]
    rw [graphVector_split k p hp hz,←slashOn_apply]
    change (regularScalar k p)⁻¹ • (principalDen k p • v+
      Complex.I • slashOn v (regularVector k p)) =
      (((principalDen k p/regularScalar k p:ℝ):ℂ)) • v +
      (Complex.I*((principalDen k p/regularScalar k p:ℝ):ℂ)) • slashOn v ((principalDen k p)⁻¹ • regularVector k p)
    rw [map_smul]
    change (((regularScalar k p:ℝ)⁻¹:ℝ):ℂ) •
      (((principalDen k p:ℝ):ℂ) • v + Complex.I • slashOn v (regularVector k p)) =
      ((principalDen k p/regularScalar k p:ℝ):ℂ) • v +
      (Complex.I*((principalDen k p/regularScalar k p:ℝ):ℂ)) •
        (((principalDen k p:ℝ)⁻¹:ℝ):ℂ) • slashOn v (regularVector k p)
    simp only [smul_add,smul_smul]
    congr 1
    · congr 1
      push_cast
      ring_nf
    · congr 1
      push_cast
      have hD : ((principalDen k p:ℝ):ℂ)≠0:=Complex.ofReal_ne_zero.mpr (principalDen_positive k p hp hz).ne'
      field_simp [hD]
      ring_nf
      rw [mul_assoc, mul_inv_cancel₀ hD, mul_one]

end
end XuGap.NativeSmoothBandFilled947
#print axioms XuGap.NativeSmoothBandFilled947.regularScalar_zero
#print axioms XuGap.NativeSmoothBandFilled947.regularScalar_relation
#print axioms XuGap.NativeSmoothBandFilled947.regularScalar_nonzero
#print axioms XuGap.NativeSmoothBandFilled947.graphEnergy_regular
#print axioms XuGap.NativeSmoothBandFilled947.slashOn_apply
#print axioms XuGap.NativeSmoothBandFilled947.filledGraphApply_eq
