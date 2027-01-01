import YM.CF.Operator.Basic
/-! Exact finite Kramers pair on one actual Hermitian eigenmode,
from a real skew charge J with J²=−I. No independent spectral pairing
choice, no assertion of the entire paired eigenbasis yet. -/
namespace Paper
open YM YM.CF Matrix Finset
noncomputable section
set_option maxHeartbeats 650000
variable {n:Type*}[Fintype n][DecidableEq n]

def actualPortPairConjVector432(J:Op n)(x:n→ℂ):n→ℂ:=J *ᵥ (fun i=>star (x i))

theorem actualPortCCMulVec432(A:Op n)(x:n→ℂ):
    (fun i=>star ((A *ᵥ x) i))=(cc A) *ᵥ (fun i=>star (x i)):=by
  ext i
  simp [Matrix.mulVec,dotProduct,map_sum,star_mul,mul_comm]

theorem actualPortPairConjSquare432(J:Op n)(hr:cc J=J)(hJ:J*J= -1)(x:n→ℂ):
    actualPortPairConjVector432 J (actualPortPairConjVector432 J x)= -x:=by
  unfold actualPortPairConjVector432
  rw [actualPortCCMulVec432,hr]
  simp only [star_star]
  rw [mulVec_mulVec,hJ,neg_mulVec,one_mulVec]

theorem actualPortSkewDotZero432(J:Op n)(hJ:Jᵀ= -J)(x:n→ℂ):
    dotProduct x (J *ᵥ x)=0:=by
  have h:dotProduct x (J *ᵥ x)=dotProduct x (Jᵀ *ᵥ x):=by
    simp only [Matrix.mulVec,dotProduct,Finset.mul_sum,transpose_apply]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    ring
  rw [hJ,neg_mulVec,dotProduct_neg] at h
  linear_combination (1/2:ℂ)*h

theorem actualPortPairEigenTwist432(H J:Op n)(hHJ:H*J=J*cc H)(lam:ℝ)(x:n→ℂ)
    (hx:H *ᵥ x=(lam:ℂ) • x):
    H *ᵥ actualPortPairConjVector432 J x=(lam:ℂ) • actualPortPairConjVector432 J x:=by
  have h:=congrArg (fun v:n→ℂ=>fun i=>star (v i)) hx
  rw [actualPortCCMulVec432] at h
  have hc:(cc H) *ᵥ (fun i=>star (x i))=(lam:ℂ) • (fun i=>star (x i)):=by
    funext i
    have hi:=congrFun h i
    simpa [Pi.smul_apply,Complex.real_smul,smul_eq_mul] using hi
  unfold actualPortPairConjVector432
  rw [mulVec_mulVec,hHJ,←mulVec_mulVec,hc,mulVec_smul]

theorem actualPortPairEigenMode432(H J:Op n)(hr:cc J=J)(hsk:Jᵀ= -J)(hJ:J*J= -1)
    (hHJ:H*J=J*cc H)(lam:ℝ)(x:n→ℂ)(h0:x≠0)(hx:H *ᵥ x=(lam:ℂ) • x):
    ∃y:n→ℂ,y≠0 ∧ H *ᵥ y=(lam:ℂ) • y ∧
      dotProduct (fun i=>star (x i)) y=0 ∧
      actualPortPairConjVector432 J y= -x:=by
  let y:=actualPortPairConjVector432 J x
  have hs:actualPortPairConjVector432 J y= -x:=actualPortPairConjSquare432 J hr hJ x
  refine ⟨y,?_,actualPortPairEigenTwist432 H J hHJ lam x hx,actualPortSkewDotZero432 J hsk _,hs⟩
  intro hy
  rw [hy] at hs
  have hz:actualPortPairConjVector432 J (0:n→ℂ)=0:=by
    unfold actualPortPairConjVector432
    have h0:(fun i=>star ((0:n→ℂ) i))=(0:n→ℂ):=by funext i;simp
    rw [h0,mulVec_zero]
  rw [hz] at hs
  exact h0 (neg_eq_zero.mp hs.symm)

end
end Paper
#print axioms Paper.actualPortPairConjSquare432
#print axioms Paper.actualPortSkewDotZero432
#print axioms Paper.actualPortPairEigenMode432
