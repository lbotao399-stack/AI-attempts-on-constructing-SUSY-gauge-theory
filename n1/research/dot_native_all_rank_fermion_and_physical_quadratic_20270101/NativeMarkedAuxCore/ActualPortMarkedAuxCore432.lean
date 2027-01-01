import ActualPortBerezinCovariance432
import ActualPortCreationVacInjective432
import ActualPortGrassmannCongruence432
import ActualPortMarkedCarWord432
import ActualPortMarkedChargeTerm432
import ActualPortMarkedProjectedRank432
import ActualPortMarkedShiftWords432
import ActualPortMarkedSubsetDegree432
import ActualPortNativeSeaChargePf432
import ActualPortPfCc432

/-! Exact body from ActualPortMarkedKernelShift432.lean; imports merged only. -/
/-! Exact upper-only shear of the literal native Paper auxiliary kernel.
The lower sigma block is retained as a mixed Fourier source. The four
quadratic factors split in the literal finite exterior algebra, not a
formal infinite series or normalized Gaussian. -/
namespace Paper
open YM YM.CF YM.CF.Fock Matrix Finset
noncomputable section
variable {n:Type*}[Fintype n][LinearOrder n]
set_option maxHeartbeats 800000

def actualPortMarkedNativeKernel432(C G D:Op n):Matrix (n⊕n) (n⊕n) ℂ:=
  fromBlocks (-(C*G)) (C*G) (C*G) (C*G*(D-1))
def actualPortMarkedUpperShear432(B:Op n):Matrix (n⊕n) (n⊕n) ℂ:=fromBlocks 1 B 0 1

theorem actualPortMarkedUpperShearDet432(B:Op n):det (actualPortMarkedUpperShear432 B)=1:=by
  unfold actualPortMarkedUpperShear432
  simp [det_fromBlocks_zero₂₁]

theorem actualPortMarkedUpperShearKernel432(B P C:Op n)(hB:B*B=B)(hBt:Bᵀ=B)(hBC:Commute B C):
    let G:=B-(1-B)
    let D:=B*P+(1-B)*(1-P)
    let R:=actualPortMarkedUpperShear432 B
    Rᵀ*actualPortMarkedNativeKernel432 C G D*R=
      fromBlocks (-(C*B)) 0 0 0 + fromBlocks (C*(1-B)) 0 0 0 +
      fromBlocks 0 (-(C*(1-B))) (-(C*(1-B))) 0 + fromBlocks 0 0 0 (C*P):=by
  intro G D R
  have hGB:G*B=B:=by unfold G;rw [sub_mul,sub_mul,hB,one_mul,sub_self,sub_zero]
  have hCGB:C*G*B=C*B:=by rw [mul_assoc,hGB]
  have hBG:B*G=B:=by unfold G;rw [mul_sub,mul_sub,hB,mul_one,sub_self,sub_zero]
  have hBCG:B*(C*G)=C*B:=by rw [←mul_assoc,hBC.eq,mul_assoc,hBG]
  have hGD:G*(D-1)=P-B:=by
    unfold G D
    calc
      _=(B*B)*P+(B-B*B)*(1-P)-(B-B*B)*P-(1-B-B+B*B)*(1-P)-(B-(1-B)):=by noncomm_ring
      _=_:=by simp only [hB,sub_self,zero_mul,add_zero,sub_zero];noncomm_ring
  have hCGD:C*G*(D-1)=C*(P-B):=by rw [mul_assoc,hGD]
  unfold R actualPortMarkedUpperShear432 actualPortMarkedNativeKernel432
  rw [fromBlocks_transpose,fromBlocks_multiply,fromBlocks_multiply]
  simp only [transpose_one,transpose_zero,hBt,zero_mul,mul_zero,one_mul,mul_one,zero_add,add_zero,mul_neg,hBCG,neg_mul,hCGB]
  rw [hCGD]
  unfold G
  simp only [fromBlocks_add]
  congr 1 <;> (try noncomm_ring)
  rw [hB]
  rw [neg_one_smul,←add_assoc,add_neg_cancel,zero_add]

variable [LinearOrder (n⊕n)]

theorem actualPortCreationGaussianOperator432{m:Type*}[Fintype m][LinearOrder m](A:Op m):
    actualPortCreationAlg432 (actualPortGrassGaussian432 A)=actualPortPairPolyOperator432 A:=by
  unfold actualPortGrassGaussian432 actualPortPairPolyOperator432
  simp only [map_sum,map_smul,map_pow,actualPortCreationForm432]

theorem actualPortGrassGaussianAdd432{m:Type*}[Fintype m][LinearOrder m](A B:Op m):
    actualPortGrassGaussian432 (A+B)=actualPortGrassGaussian432 A*actualPortGrassGaussian432 B:=by
  apply actualPortCreationVacInjective432
  change acts (actualPortCreationAlg432 (actualPortGrassGaussian432 (A+B))) (vacuum m)=
    acts (actualPortCreationAlg432 (actualPortGrassGaussian432 A*actualPortGrassGaussian432 B)) (vacuum m)
  rw [actualPortCreationGaussian432,map_mul,act_mul,actualPortCreationGaussian432,actualPortCreationGaussianOperator432,actualPortPairPolyAdd432]

theorem actualPortMarkedUpperShearGaussian432(B P C:Op n)(hB:B*B=B)(hBt:Bᵀ=B)(hBC:Commute B C):
    let G:=B-(1-B)
    let D:=B*P+(1-B)*(1-P)
    let R:=actualPortMarkedUpperShear432 B
    ExteriorAlgebra.map Rᵀ.toLin' (actualPortGrassGaussian432 (actualPortMarkedNativeKernel432 C G D))=
      actualPortGrassGaussian432 (fromBlocks (-(C*B)) 0 0 0)*
      actualPortGrassGaussian432 (fromBlocks (C*(1-B)) 0 0 0)*
      actualPortGrassGaussian432 (fromBlocks 0 (-(C*(1-B))) (-(C*(1-B))) 0)*
      actualPortGrassGaussian432 (fromBlocks 0 0 0 (C*P)):=by
  intro G D R
  calc
    _=actualPortGrassGaussian432 (Rᵀ*actualPortMarkedNativeKernel432 C G D*(Rᵀ)ᵀ):=actualPortGrassMapGaussian432 Rᵀ _
    _=_:=by
      rw [transpose_transpose,actualPortMarkedUpperShearKernel432 B P C hB hBt hBC]
      simp_rw [actualPortGrassGaussianAdd432]
end
end Paper
#print axioms Paper.actualPortMarkedUpperShearKernel432
#print axioms Paper.actualPortGrassGaussianAdd432
#print axioms Paper.actualPortMarkedUpperShearGaussian432


/-! Exact body from ActualPortMarkedKernelDegrees432.lean; imports merged only. -/
/-! Three disjoint finite variable rosters for the actual shifted kernel.
Every nonzero entry of each literal quadratic block has prescribed
upper-sigma, lower-sigma, and lambda degree. -/
namespace Paper
open YM YM.CF YM.CF.Fock Matrix Finset
noncomputable section
variable {n:Type*}[Fintype n][LinearOrder n][LinearOrder (n⊕n)]
set_option maxHeartbeats 1600000

def actualPortMarkedUpperSigma432 (s:Finset n):Finset (n⊕n):=sᶜ.map ⟨Sum.inl,Sum.inl_injective⟩
def actualPortMarkedLowerSigma432 (s:Finset n):Finset (n⊕n):=s.map ⟨Sum.inl,Sum.inl_injective⟩
def actualPortMarkedLambda432:Finset (n⊕n):=(univ:Finset n).map ⟨Sum.inr,Sum.inr_injective⟩

def actualPortMarkedBlocks432 (s:Finset n)(C P:Op n):Fin 4→Op (n⊕n)
  | 0 => fromBlocks (-(C*cutM sᶜ)) 0 0 0
  | 1 => fromBlocks (C*cutM s) 0 0 0
  | 2 => fromBlocks 0 (-(C*cutM s)) (-(C*cutM s)) 0
  | 3 => fromBlocks 0 0 0 (C*P)

def actualPortMarkedDegreeTriple432:Fin 4→ℕ×ℕ×ℕ
  | 0 => (2,0,0)
  | 1 => (0,2,0)
  | 2 => (0,1,1)
  | 3 => (0,0,2)

theorem actualPortMarkedCutSupported432 (s:Finset n)(C:Op n)(hC:Commute (cutM s) C)(i j:n)
    (h:(C*cutM s) i j≠0):i∈s ∧ j∈s:=by
  have hj:j∈s:=by
    by_contra hj
    apply h
    simp [cutM,Matrix.mul_diagonal,hj]
  have hi:i∈s:=by
    by_contra hi
    apply h
    rw [←hC.eq]
    simp [cutM,Matrix.diagonal_mul,hi]
  exact ⟨hi,hj⟩

@[simp] theorem actualPortUpperSigmaInl432 (s:Finset n)(i:n):Sum.inl i∈actualPortMarkedUpperSigma432 s↔i∉s:=by simp [actualPortMarkedUpperSigma432]
@[simp] theorem actualPortUpperSigmaInr432 (s:Finset n)(i:n):Sum.inr i∉actualPortMarkedUpperSigma432 s:=by simp [actualPortMarkedUpperSigma432]
@[simp] theorem actualPortLowerSigmaInl432 (s:Finset n)(i:n):Sum.inl i∈actualPortMarkedLowerSigma432 s↔i∈s:=by simp [actualPortMarkedLowerSigma432]
@[simp] theorem actualPortLowerSigmaInr432 (s:Finset n)(i:n):Sum.inr i∉actualPortMarkedLowerSigma432 s:=by simp [actualPortMarkedLowerSigma432]
@[simp] theorem actualPortLambdaInl432 (i:n):Sum.inl i∉actualPortMarkedLambda432 (n:=n):=by simp [actualPortMarkedLambda432]
@[simp] theorem actualPortLambdaInr432 (i:n):Sum.inr i∈actualPortMarkedLambda432 (n:=n):=by simp [actualPortMarkedLambda432]

def actualPortMarkedEntryDegree432 (s:Finset n)(i j:n⊕n)(d:ℕ×ℕ×ℕ):Prop:=
    (if i∈actualPortMarkedUpperSigma432 s then 1 else 0)+(if j∈actualPortMarkedUpperSigma432 s then 1 else 0)=d.1 ∧
    (if i∈actualPortMarkedLowerSigma432 s then 1 else 0)+(if j∈actualPortMarkedLowerSigma432 s then 1 else 0)=d.2.1 ∧
    (if i∈actualPortMarkedLambda432 (n:=n) then 1 else 0)+(if j∈actualPortMarkedLambda432 (n:=n) then 1 else 0)=d.2.2

theorem actualPortMarkedBlock0Entry432 (s:Finset n)(C P:Op n)(hC:Commute (cutM sᶜ) C)(i j:n⊕n)
    (h:actualPortMarkedBlocks432 s C P 0 i j≠0):actualPortMarkedEntryDegree432 s i j (2,0,0):=by
  rcases i with i|i <;> rcases j with j|j <;> simp [actualPortMarkedBlocks432] at h
  obtain ⟨hi,hj⟩:=actualPortMarkedCutSupported432 sᶜ C hC i j h
  simp [actualPortMarkedEntryDegree432,mem_compl.mp hi,mem_compl.mp hj]

theorem actualPortMarkedBlock1Entry432 (s:Finset n)(C P:Op n)(hC:Commute (cutM s) C)(i j:n⊕n)
    (h:actualPortMarkedBlocks432 s C P 1 i j≠0):actualPortMarkedEntryDegree432 s i j (0,2,0):=by
  rcases i with i|i <;> rcases j with j|j <;> simp [actualPortMarkedBlocks432] at h
  obtain ⟨hi,hj⟩:=actualPortMarkedCutSupported432 s C hC i j h
  simp [actualPortMarkedEntryDegree432,hi,hj]

theorem actualPortMarkedBlock2Entry432 (s:Finset n)(C P:Op n)(hC:Commute (cutM s) C)(i j:n⊕n)
    (h:actualPortMarkedBlocks432 s C P 2 i j≠0):actualPortMarkedEntryDegree432 s i j (0,1,1):=by
  rcases i with i|i <;> rcases j with j|j <;> simp [actualPortMarkedBlocks432] at h
  · obtain ⟨hi,hj⟩:=actualPortMarkedCutSupported432 s C hC i j h
    simp [actualPortMarkedEntryDegree432,hi,hj]
  · obtain ⟨hi,hj⟩:=actualPortMarkedCutSupported432 s C hC i j h
    simp [actualPortMarkedEntryDegree432,hi,hj]

theorem actualPortMarkedBlock3Entry432 (s:Finset n)(C P:Op n)(i j:n⊕n)
    (h:actualPortMarkedBlocks432 s C P 3 i j≠0):actualPortMarkedEntryDegree432 s i j (0,0,2):=by
  rcases i with i|i <;> rcases j with j|j <;> simp [actualPortMarkedBlocks432] at h
  simp [actualPortMarkedEntryDegree432]

theorem actualPortMarkedEntryDegrees432 (s:Finset n)(C P:Op n)
    (hC:Commute (cutM s) C)(hCc:Commute (cutM sᶜ) C)(k:Fin 4)(i j:n⊕n)
    (h:actualPortMarkedBlocks432 s C P k i j≠0):
    actualPortMarkedEntryDegree432 s i j (actualPortMarkedDegreeTriple432 k):=by
  fin_cases k
  · exact actualPortMarkedBlock0Entry432 s C P hCc i j h
  · exact actualPortMarkedBlock1Entry432 s C P hC i j h
  · exact actualPortMarkedBlock2Entry432 s C P hC i j h
  · exact actualPortMarkedBlock3Entry432 s C P i j h

theorem actualPortMarkedBlockDegrees432 (s:Finset n)(C P:Op n)
    (hC:Commute (cutM s) C)(hCc:Commute (cutM sᶜ) C)(k:Fin 4):
    let d:=actualPortMarkedDegreeTriple432 k
    let x:=actualPortGrassForm432 (actualPortMarkedBlocks432 s C P k)
    actualPortSubsetDegree432 (actualPortMarkedUpperSigma432 s) d.1 x ∧
    actualPortSubsetDegree432 (actualPortMarkedLowerSigma432 s) d.2.1 x ∧
    actualPortSubsetDegree432 (actualPortMarkedLambda432 (n:=n)) d.2.2 x:=by
  intro d x
  have hentry:=actualPortMarkedEntryDegrees432 s C P hC hCc k
  constructor
  · apply actualPortSubsetDegreeForm432
    intro i j h
    by_cases hi:i∈actualPortMarkedUpperSigma432 s <;> by_cases hj:j∈actualPortMarkedUpperSigma432 s <;> simpa [hi,hj,d] using (hentry i j h).1
  constructor
  · apply actualPortSubsetDegreeForm432
    intro i j h
    by_cases hi:i∈actualPortMarkedLowerSigma432 s <;> by_cases hj:j∈actualPortMarkedLowerSigma432 s <;> simpa [hi,hj,d] using (hentry i j h).2.1
  · apply actualPortSubsetDegreeForm432
    intro i j h
    by_cases hi:i∈actualPortMarkedLambda432 (n:=n) <;> by_cases hj:j∈actualPortMarkedLambda432 (n:=n) <;> simpa [hi,hj,d] using (hentry i j h).2.2
end
end Paper
#print axioms Paper.actualPortMarkedCutSupported432
#print axioms Paper.actualPortMarkedBlockDegrees432


/-! Exact body from ActualPortMarkedConjugateRank432.lean; imports merged only. -/
/-! The actual post-shear lambda block is C P, not P C. For constant
real C and the original antiunitary spectral pairing it is exactly the
projected pair form for the conjugate occupied projection. -/
namespace Paper
open YM YM.CF YM.CF.Fock Matrix Finset
noncomputable section
variable {n:Type*}[Fintype n][LinearOrder n]
set_option maxHeartbeats 500000

theorem actualPortCCProjection432 (P:Op n)(hP:IsStarProjection P):IsStarProjection (cc P):=by
  constructor
  · change cc P*cc P=cc P
    rw [←cc_mul,hP.isIdempotentElem.eq]
  · change star (cc P)=cc P
    rw [←cc_star,hP.isSelfAdjoint.star_eq]

theorem actualPortCCTrace432 (P:Op n)(r:ℕ)(hr:P.trace=(r:ℂ)):(cc P).trace=(r:ℂ):=by
  have h: (cc P).trace=star P.trace:=by simp [Matrix.trace,map_sum]
  rw [h,hr]
  simp

theorem actualPortCPProjected432 (P C:Op n)(hP:IsStarProjection P)(hCr:cc C=C)(hPC:P*C=C*cc P):
    cc P*C*(cc P)ᵀ=C*P:=by
  have hPc:cc (P*C)=C*P:=by
    have h:=congrArg cc hPC
    simpa only [cc_mul,hCr,cc_cc] using h
  have hPt:cc P=Pᵀ:=by rw [cc,hP.isSelfAdjoint.star_eq]
  have h:cc P*C=C*P:=by simpa only [cc_mul,hCr] using hPc
  rw [h,hPt,transpose_transpose,mul_assoc,hP.isIdempotentElem.eq]

theorem actualPortCPPowerZero432 (P C:Op n)(hP:IsStarProjection P)(hCr:cc C=C)(hPC:P*C=C*cc P)
    (r:ℕ)(hr:P.trace=(r:ℂ))(k:ℕ)(hk:r<2*k):actualPortGrassForm432 (C*P)^k=0:=by
  rw [←actualPortCPProjected432 P C hP hCr hPC]
  exact actualPortMarkedProjectedPowerZero432 (cc P) C (actualPortCCProjection432 P hP) r (actualPortCCTrace432 P r hr) k hk

theorem actualPortCPTopFilled432 (P C:Op n)(hP:IsStarProjection P)(hCr:cc C=C)(hPC:P*C=C*cc P)
    (r:ℕ)(hr:P.trace=(r:ℂ))(hcap:r≤Fintype.card n):
    actualPortCreationVac432 (∑ k∈range (Fintype.card n+1),if k*2=r then (k.factorial:ℂ)⁻¹•actualPortGrassForm432 (C*P)^k else 0)=filled (cc P) C:=by
  rw [←actualPortCPProjected432 P C hP hCr hPC]
  exact actualPortMarkedProjectedTopFilled432 (cc P) C (actualPortCCProjection432 P hP) r (actualPortCCTrace432 P r hr) hcap
end
end Paper
#print axioms Paper.actualPortCCProjection432
#print axioms Paper.actualPortCPProjected432
#print axioms Paper.actualPortCPPowerZero432
#print axioms Paper.actualPortCPTopFilled432


/-! Exact body from ActualPortMarkedLambdaEmbedding432.lean; imports merged only. -/
/-! Literal exterior inclusion of the native lambda variables in the
doubled sigma/lambda polynomial. Over-rank lambda powers vanish by
mapping the actual native projected power; no Fock hoist is needed for
this rank bound. -/
namespace Paper
open YM YM.CF YM.CF.Fock Matrix Finset
noncomputable section
variable {n:Type*}[Fintype n][LinearOrder n][LinearOrder (n⊕n)]
set_option maxHeartbeats 700000

def actualPortLambdaLinear432:(n→ℂ)→ₗ[ℂ]((n⊕n)→ℂ) where
  toFun x:=Sum.elim 0 x
  map_add' x y:=by funext i;cases i <;> simp
  map_smul' c x:=by funext i;cases i <;> simp

theorem actualPortLambdaMapGen432(i:n):
    ExteriorAlgebra.map (actualPortLambdaLinear432 (n:=n)) (actualPortGrassGen432 i)=
      actualPortGrassGen432 (Sum.inr i:n⊕n):=by
  unfold actualPortGrassGen432
  rw [ExteriorAlgebra.map_apply_ι]
  congr 1
  funext j
  rcases j with j|j <;> simp [actualPortLambdaLinear432,Pi.single_apply]

theorem actualPortLambdaMapForm432(C:Op n):
    ExteriorAlgebra.map (actualPortLambdaLinear432 (n:=n)) (actualPortGrassForm432 C)=
      actualPortGrassForm432 (fromBlocks 0 0 0 C:Op (n⊕n)):=by
  unfold actualPortGrassForm432
  simp only [map_smul,map_sum,map_mul,actualPortLambdaMapGen432,Fintype.sum_sum_type,fromBlocks_apply₁₁,fromBlocks_apply₁₂,fromBlocks_apply₂₁,fromBlocks_apply₂₂,Matrix.zero_apply,zero_smul,Finset.sum_const_zero,add_zero,zero_add]

theorem actualPortMarkedLambdaEmbeddedPowerZero432(P C:Op n)(hP:IsStarProjection P)(hCr:cc C=C)(hPC:P*C=C*cc P)
    (r:ℕ)(hr:P.trace=(r:ℂ))(k:ℕ)(hk:r<2*k):
    actualPortGrassForm432 (fromBlocks 0 0 0 (C*P):Op (n⊕n))^k=0:=by
  rw [←actualPortLambdaMapForm432,←map_pow,actualPortCPPowerZero432 P C hP hCr hPC r hr k hk,map_zero]
end
end Paper
#print axioms Paper.actualPortLambdaMapGen432
#print axioms Paper.actualPortLambdaMapForm432
#print axioms Paper.actualPortMarkedLambdaEmbeddedPowerZero432


/-! Exact body from ActualPortMarkedShiftSourceMap432.lean; imports merged only. -/
/-! Literal upper shear on physical sigma source. The source list is
ordered, and its expansion is exactly the same Grassmann substitution
used by the shifted auxiliary kernel. -/
namespace Paper
open YM YM.CF YM.CF.Fock Matrix Finset
noncomputable section
variable {n:Type*}[Fintype n][LinearOrder n][LinearOrder (n⊕n)]
set_option maxHeartbeats 700000

theorem actualPortMarkedShearGen432 (s:Finset n)(i:n):
    ExteriorAlgebra.map (actualPortMarkedUpperShear432 (cutM sᶜ))ᵀ.toLin'
      (actualPortGrassGen432 (Sum.inl i))=actualPortShiftSource432 s i:=by
  calc
    _=∑a,(actualPortMarkedUpperShear432 (cutM sᶜ))ᵀ a (Sum.inl i)•actualPortGrassGen432 a:=actualPortGrassMapGen432 _ _
    _=_:=by
      rw [Fintype.sum_sum_type]
      unfold actualPortMarkedUpperShear432 actualPortShiftSource432
      simp only [transpose_apply,fromBlocks_apply₁₁,fromBlocks_apply₁₂,cutM,Matrix.diagonal_apply,ite_smul,zero_smul,one_smul,
        Finset.sum_ite_eq',Finset.sum_ite_eq,mem_univ,if_true]
      by_cases hi:i∈s <;> simp [hi,Matrix.one_apply,eq_comm]

theorem actualPortMarkedShearWord432 (s:Finset n)(l:List n):
    ExteriorAlgebra.map (actualPortMarkedUpperShear432 (cutM sᶜ))ᵀ.toLin'
      (actualPortGrassWord432 (l.map (Sum.inl : n→n⊕n)))=
    ((actualPortShiftExpand432 s l).map actualPortGrassWord432).sum:=by
  rw [actualPortShiftExpandSum432]
  induction l with
  | nil => simp [actualPortGrassWord432]
  | cons i l ih =>
    change ExteriorAlgebra.map (actualPortMarkedUpperShear432 (cutM sᶜ))ᵀ.toLin'
      (actualPortGrassGen432 (Sum.inl i)*actualPortGrassWord432 (l.map (Sum.inl:n→n⊕n)))=_
    rw [map_mul,actualPortMarkedShearGen432,ih]
    rfl

theorem actualPortMarkedShearTop432 (s:Finset n)(x:actualPortGrass432 (n⊕n)):
    actualPortBerezinLight432 (ExteriorAlgebra.map (actualPortMarkedUpperShear432 (cutM sᶜ))ᵀ.toLin' x)=
    actualPortBerezinLight432 x:=by
  rw [actualPortBerezinMapApply432,LinearMap.det_toLin',Matrix.det_transpose,actualPortMarkedUpperShearDet432,one_mul]
end
end Paper
#print axioms Paper.actualPortMarkedShearGen432
#print axioms Paper.actualPortMarkedShearWord432
#print axioms Paper.actualPortMarkedShearTop432


/-! Exact body from ActualPortMarkedPhysicalChargeBlocks432.lean; imports merged only. -/
/-! Exact actual constant real skew unitary charge restricted to the
lower half. Its square and supports are the hypotheses of the literal
CAR Fourier transform; no fitted reader basis is used. -/
namespace Paper
open YM YM.CF YM.CF.Fock Matrix Finset
noncomputable section
variable {n:Type*}[Fintype n][LinearOrder n][LinearOrder (n⊕n)]
set_option maxHeartbeats 500000

theorem actualPortCCutComplement432 (s:Finset n):1-cutM s=cutM sᶜ:=by
  ext i j
  simp [cutM,Matrix.diagonal_apply,Matrix.one_apply,Finset.mem_compl] <;> split_ifs <;> ring

theorem actualPortMarkedComplementCommute432 (s:Finset n)(C:Op n)(hC:Commute (cutM sᶜ) C):Commute (cutM s) C:=by
  have he:cutM s=1-cutM sᶜ:=by rw [actualPortCCutComplement432,compl_compl]
  rw [he]
  show (1-cutM sᶜ)*C=C*(1-cutM sᶜ)
  rw [sub_mul,mul_sub,one_mul,mul_one,hC.eq]

theorem actualPortMarkedChargeFourierData432 (s:Finset n)(C:Op n)
    (hC:Cᵀ= -C)(hCr:cc C=C)(hU:C*star C=1)(hComm:Commute (cutM s) C):
    let J:=C*cutM s
    Jᵀ= -J ∧ J*J= -cutM s ∧
      (∀i j,i∉s→J i j=0) ∧ (∀i j,j∉s→J i j=0):=by
  intro J
  have hs:star C= -C:=by
    have h:=congrArg Matrix.transpose hCr
    simpa [cc,transpose_transpose,hC] using h
  have hC2:C*C= -1:=by
    rw [hs,mul_neg] at hU
    exact neg_eq_iff_eq_neg.mp hU
  have hJs:Jᵀ= -J:=by
    unfold J
    rw [transpose_mul,self_t,hC,mul_neg,hComm.eq]
  have hJ2:J*J= -cutM s:=by
    unfold J
    calc
      _=C*(cutM s*C)*cutM s:=by noncomm_ring
      _=(C*C)*(cutM s*cutM s):=by rw [hComm.eq];noncomm_ring
      _=_:=by rw [hC2,(cutM_idp s).1,neg_mul,one_mul]
  exact ⟨hJs,hJ2,fun i j hi=>by by_contra hn;exact hi (actualPortMarkedCutSupported432 s C hComm i j hn).1,
    fun i j hj=>by by_contra hn;exact hj (actualPortMarkedCutSupported432 s C hComm i j hn).2⟩
end
end Paper
#print axioms Paper.actualPortMarkedChargeFourierData432


/-! Exact body from ActualPortMarkedFilledConjugate432.lean; imports merged only. -/
/-! Literal coefficientwise conjugation of the actual rank filled wave.
This is needed because the post-shear lambda form is CP, rather than PC;
no arbitrary field-dependent phase may be inserted. -/
namespace Paper
open YM YM.CF YM.CF.Fock Matrix Finset
noncomputable section
variable {n:Type*}[Fintype n][LinearOrder n]
set_option maxHeartbeats 700000

theorem actualPortMarkedFilledCC432 (P C:Op n)(hP:IsStarProjection P)(hC:Cᵀ= -C)(hCr:cc C=C)
    (hPC:P*C=C*cc P)(r:ℕ)(hr:P.trace=(r:ℂ))(hcap:r≤Fintype.card n)(t:Finset n):
    (filled (cc P) C).ofLp t=star ((filled P C).ofLp t):=by
  by_cases ht:t.card=r
  · rw [actualPortPairWaveProjectionTop432 (cc P) C (actualPortCCProjection432 P hP) r (actualPortCCTrace432 P r hr) hcap t (by omega),
      actualPortPairWaveProjectionTop432 P C hP r hr hcap t (by omega)]
    have hproj:(cc P)*C*(cc P)ᵀ=cc (P*C*Pᵀ):=by
      rw [actualPortCPProjected432 P C hP hCr hPC]
      have hPcc: cc P=Pᵀ:=by rw [cc,hP.isSelfAdjoint.star_eq]
      have hPCP:P*C*Pᵀ=P*C:=by rw [←hPcc,mul_assoc,←hPC,←mul_assoc,hP.isIdempotentElem.eq]
      rw [hPCP]
      have hh:=congrArg cc hPC
      simpa only [cc_mul,hCr,cc_cc] using hh.symm
    rw [hproj]
    exact actualPortPfCc432 _ (by rw [transpose_mul,transpose_mul,transpose_transpose,hC,neg_mul,mul_neg,←mul_assoc]) t
  · have hzero:∀Q:Op n,IsStarProjection Q→Q.trace=(r:ℂ)→(filled Q C).ofLp t=0:=by
      intro Q hQ hQr
      unfold filled
      rw [actualPortLineIsGradeQuant432 Q hQ r hQr hcap,act_mul,selector,cut_apply,if_neg (by simpa using ht)]
    rw [hzero P hP hr,hzero (cc P) (actualPortCCProjection432 P hP) (actualPortCCTrace432 P r hr),star_zero]
end
end Paper
#print axioms Paper.actualPortMarkedFilledCC432


/-! Exact body from ActualPortMarkedCCRows432.lean; imports merged only. -/
/-! Real actual finite CAR matrices commute coefficientwise conjugation.
The identity also handles arbitrary ordered words, so complex source
coefficients can be transported by explicit conjugation. -/
namespace Paper
open YM YM.CF YM.CF.Fock Matrix Finset
noncomputable section
variable {n:Type*}[Fintype n][LinearOrder n]
set_option maxHeartbeats 700000

def actualPortWaveCC432 (w:Wave n):Wave n:=WithLp.toLp 2 (fun t=>star (w.ofLp t))

theorem actualPortWaveCCPut432 (i:n)(w:Wave n):
    acts (put i) (actualPortWaveCC432 w)=actualPortWaveCC432 (acts (put i) w):=by
  apply PiLp.ext
  intro t
  rw [put_row]
  change (if i∈t then parity i t*star (w.ofLp (t.erase i)) else 0)=star ((acts (put i) w).ofLp t)
  rw [put_row]
  split_ifs <;> simp [star_mul',parity_star]

theorem actualPortWaveCCTake432 (i:n)(w:Wave n):
    acts (takeF i) (actualPortWaveCC432 w)=actualPortWaveCC432 (acts (takeF i) w):=by
  apply PiLp.ext
  intro t
  rw [take_row]
  change (if i∈t then 0 else parity i t*star (w.ofLp (insert i t)))=star ((acts (takeF i) w).ofLp t)
  rw [take_row]
  split_ifs <;> simp [star_mul',parity_star]

theorem actualPortWaveCCActs432 (A:FC n)(w:Wave n):
    acts (cc A) (actualPortWaveCC432 w)=actualPortWaveCC432 (acts A w):=by
  apply PiLp.ext
  intro t
  rw [act_at]
  change ∑u,star (A t u)*star (w.ofLp u)=star ((acts A w).ofLp t)
  change (∑u,star (A t u)*star (w.ofLp u))=star (∑u,A t u*w.ofLp u)
  rw [star_sum]
  exact sum_congr rfl fun i hi=> (star_mul' _ _).symm

theorem actualPortWaveCCFilled432 (P C:Op n)(hP:IsStarProjection P)(hC:Cᵀ= -C)(hCr:cc C=C)
    (hPC:P*C=C*cc P)(r:ℕ)(hr:P.trace=(r:ℂ))(hcap:r≤Fintype.card n):
    filled (cc P) C=actualPortWaveCC432 (filled P C):=by
  apply PiLp.ext
  exact actualPortMarkedFilledCC432 P C hP hC hCr hPC r hr hcap
end
end Paper
#print axioms Paper.actualPortWaveCCPut432
#print axioms Paper.actualPortWaveCCTake432
#print axioms Paper.actualPortWaveCCActs432
#print axioms Paper.actualPortWaveCCFilled432


/-! Exact body from ActualPortMarkedReaderTransform432.lean; imports merged only. -/
/-! The physical lower source coordinate is Fourier-rotated by the
constant charge block; the old raw reader convention lower = −take is
recovered by the explicit inverse rotation, not by identifying labels. -/
namespace Paper
open YM YM.CF YM.CF.Fock Matrix Finset
noncomputable section
variable {n:Type*}[Fintype n][LinearOrder n][LinearOrder (n⊕n)]
set_option maxHeartbeats 500000

theorem actualPortMarkedLowerReaderInverse432 (s:Finset n)(J:Op n)(hSq:J*J= -cutM s)
    (hSupport:∀i r,r∉s→J i r=0)(q:n)(hq:q∈s):
    -(∑r,J q r•actualPortMarkedFourierOp432 s J r)= -takeF (Sum.inr q:n⊕n):=by
  have hterm:∀r,J q r•actualPortMarkedFourierOp432 s J r=J q r• (-(∑t,J r t•takeF (Sum.inr t:n⊕n))) :=by
    intro r
    by_cases hr:r∈s
    · rw [actualPortMarkedFourierOp432,if_pos hr]
    · rw [hSupport q r hr,zero_smul,zero_smul]
  simp_rw [hterm,smul_neg,Finset.sum_neg_distrib,neg_neg,Finset.smul_sum,smul_smul]
  rw [Finset.sum_comm]
  simp only [←Finset.sum_smul,←Matrix.mul_apply,hSq,Matrix.neg_apply,cutM,Matrix.diagonal_apply,ite_smul,neg_smul,zero_smul,one_smul]
  simp [hq]
end
end Paper
#print axioms Paper.actualPortMarkedLowerReaderInverse432


/-! Exact body from ActualPortMarkedFiniteCollapse432.lean; imports merged only. -/
/-! Pure finite sum collapse retaining multiplicity. Once the literal
term selection proves zeros, the four power sums and ordered source
expansion collapse to a single source branch and fixed upper/lambda
homogeneous degrees. Cross powers remain uncut. -/
namespace Paper
open Finset
noncomputable section
set_option maxHeartbeats 500000

theorem actualPortListFilterSum432{ι R:Type*}[AddMonoid R](L:List ι)(p:ι→Bool)(f:ι→R)
    (h:∀a∈L,p a=false→f a=0):
    (L.map f).sum=((L.filter p).map f).sum:=by
  induction L with
  | nil => rfl
  | cons i L ih =>
    have hh:=ih (fun a ha=>h a (List.mem_cons_of_mem _ ha))
    cases hp:p i with
    | false => simp [hp,hh,h i (List.mem_cons_self) hp]
    | true => simp [hp,hh]

theorem actualPortMarkedSourceSumCollapse432{n R:Type*}[Fintype n][LinearOrder n][LinearOrder (n⊕n)][AddMonoid R]
    (s:Finset n)(l:List n)(f:List (n⊕n)→R)
    (h:∀t∈actualPortShiftExpand432 s l,(t.filter (actualPortRetainedUpper432 s)).length≠0→f t=0):
    ((actualPortShiftExpand432 s l).map f).sum=f (actualPortShiftMain432 s l):=by
  rw [actualPortListFilterSum432 (actualPortShiftExpand432 s l)
    (fun t=>(t.filter (actualPortRetainedUpper432 s)).isEmpty) f]
  · rw [actualPortShiftUniqueMain432]
    simp
  · intro t ht he
    apply h t ht
    simpa [List.isEmpty_iff_length_eq_zero] using he

theorem actualPortMarkedFourSumCollapse432{R:Type*}[AddCommMonoid R](c u r:ℕ)
    (f:ℕ→ℕ→ℕ→ℕ→R)
    (h:∀α β k j,α<c→β<c→k<c→j<c→(β≠0∨2*α≠u∨2*j≠r)→f α β k j=0)
    (hc:0<c):
    ∑α∈range c,∑β∈range c,∑k∈range c,∑j∈range c,f α β k j=
      ∑α∈range c with 2*α=u,∑k∈range c,∑j∈range c with 2*j=r,f α 0 k j:=by
  classical
  rw [sum_filter]
  apply sum_congr rfl
  intro α hα
  by_cases hau:2*α=u
  · rw [if_pos hau,sum_eq_single 0]
    · apply sum_congr rfl
      intro k hk
      rw [sum_filter]
      apply sum_congr rfl
      intro j hj
      split_ifs with hjr
      · rfl
      · exact h α 0 k j (mem_range.mp hα) hc (mem_range.mp hk) (mem_range.mp hj) (Or.inr (Or.inr hjr))
    · intro β hβ he
      apply sum_eq_zero
      intro k hk
      apply sum_eq_zero
      intro j hj
      exact h α β k j (mem_range.mp hα) (mem_range.mp hβ) (mem_range.mp hk) (mem_range.mp hj) (Or.inl he)
    · simp [hc]
  · rw [if_neg hau]
    apply sum_eq_zero
    intro β hβ
    apply sum_eq_zero
    intro k hk
    apply sum_eq_zero
    intro j hj
    exact h α β k j (mem_range.mp hα) (mem_range.mp hβ) (mem_range.mp hk) (mem_range.mp hj) (Or.inr (Or.inl hau))
end
end Paper
#print axioms Paper.actualPortMarkedSourceSumCollapse432
#print axioms Paper.actualPortMarkedFourSumCollapse432


/-! Exact body from ActualPortMarkedTermDegrees432.lean; imports merged only. -/
/-! Exact triple degree of a shifted source summand times all four
literal quadratic powers. The degree-selection conclusion is the
actual Berezin charge constraint. -/
namespace Paper
open YM YM.CF YM.CF.Fock Matrix Finset
noncomputable section
variable {n:Type*}[Fintype n][LinearOrder n][LinearOrder (n⊕n)]
set_option maxHeartbeats 900000

def actualPortMarkedQuadTerm432 (s:Finset n)(C P:Op n)(α β k j:ℕ)(t:List (n⊕n)):actualPortGrass432 (n⊕n):=
    actualPortGrassForm432 (actualPortMarkedBlocks432 s C P 0)^α *
    actualPortGrassForm432 (actualPortMarkedBlocks432 s C P 1)^β *
    actualPortGrassForm432 (actualPortMarkedBlocks432 s C P 2)^k *
    actualPortGrassForm432 (actualPortMarkedBlocks432 s C P 3)^j *
    actualPortGrassWord432 t

theorem actualPortMarkedQuadDegrees432 (s:Finset n)(C P:Op n)
    (hC:Commute (cutM s) C)(hCc:Commute (cutM sᶜ) C)
    (l:List n)(t:List (n⊕n))(ht:t∈actualPortShiftExpand432 s l)(α β k j:ℕ):
    let a:=(l.filter fun i=>i∉s).length
    let b:=(l.filter fun i=>i∈s).length
    let m:=(t.filter (actualPortRetainedUpper432 s)).length
    let x:=actualPortMarkedQuadTerm432 s C P α β k j t
    actualPortSubsetDegree432 (actualPortMarkedUpperSigma432 s) (2*α+m) x ∧
    actualPortSubsetDegree432 (actualPortMarkedLowerSigma432 s) (2*β+b+k) x ∧
    actualPortSubsetDegree432 (actualPortMarkedLambda432 (n:=n)) (2*j+(a-m)+k) x:=by
  intro a b m x
  letI : DecidableEq (n⊕n) := (inferInstance : LinearOrder (n⊕n)).toDecidableEq
  have h0:=actualPortMarkedBlockDegrees432 s C P hC hCc 0
  have h1:=actualPortMarkedBlockDegrees432 s C P hC hCc 1
  have h2:=actualPortMarkedBlockDegrees432 s C P hC hCc 2
  have h3:=actualPortMarkedBlockDegrees432 s C P hC hCc 3
  obtain ⟨hm,hb,ha⟩:=actualPortShiftCount432 s l t ht
  have hu:(fun i:n⊕n=>decide (i∈actualPortMarkedUpperSigma432 s))=actualPortRetainedUpper432 s:=by
    funext i;cases i <;> simp [actualPortMarkedUpperSigma432,actualPortRetainedUpper432]
  have hv:(fun i:n⊕n=>decide (i∈actualPortMarkedLowerSigma432 s))=actualPortRetainedLower432 s:=by
    funext i;cases i <;> simp [actualPortMarkedLowerSigma432,actualPortRetainedLower432]
  have hw:(fun i:n⊕n=>decide (i∈actualPortMarkedLambda432 (n:=n)))=actualPortRetainedLambda432 (n:=n):=by
    funext i;cases i <;> simp [actualPortMarkedLambda432,actualPortRetainedLambda432]
  have hwu:=actualPortGrassWordSubsetDegree432 (actualPortMarkedUpperSigma432 s) t
  have hwv:=actualPortGrassWordSubsetDegree432 (actualPortMarkedLowerSigma432 s) t
  have hww:=actualPortGrassWordSubsetDegree432 (actualPortMarkedLambda432 (n:=n)) t
  rw [hu] at hwu
  rw [hv,hb] at hwv
  rw [hw,ha] at hww
  unfold x actualPortMarkedQuadTerm432
  constructor
  · have h:=actualPortSubsetDegreeMul432 (actualPortMarkedUpperSigma432 s)
      (actualPortSubsetDegreeMul432 _ (actualPortSubsetDegreeMul432 _ (actualPortSubsetDegreeMul432 _
        (actualPortSubsetDegreePow432 _ h0.1 α) (actualPortSubsetDegreePow432 _ h1.1 β))
        (actualPortSubsetDegreePow432 _ h2.1 k)) (actualPortSubsetDegreePow432 _ h3.1 j)) hwu
    simpa [actualPortMarkedDegreeTriple432,m] using h
  constructor
  · have h:=actualPortSubsetDegreeMul432 (actualPortMarkedLowerSigma432 s)
      (actualPortSubsetDegreeMul432 _ (actualPortSubsetDegreeMul432 _ (actualPortSubsetDegreeMul432 _
        (actualPortSubsetDegreePow432 _ h0.2.1 α) (actualPortSubsetDegreePow432 _ h1.2.1 β))
        (actualPortSubsetDegreePow432 _ h2.2.1 k)) (actualPortSubsetDegreePow432 _ h3.2.1 j)) hwv
    simpa [actualPortMarkedDegreeTriple432,b,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using h
  · have h:=actualPortSubsetDegreeMul432 (actualPortMarkedLambda432 (n:=n))
      (actualPortSubsetDegreeMul432 _ (actualPortSubsetDegreeMul432 _ (actualPortSubsetDegreeMul432 _
        (actualPortSubsetDegreePow432 _ h0.2.2 α) (actualPortSubsetDegreePow432 _ h1.2.2 β))
        (actualPortSubsetDegreePow432 _ h2.2.2 k)) (actualPortSubsetDegreePow432 _ h3.2.2 j)) hww
    simpa [actualPortMarkedDegreeTriple432,a,m,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using h

theorem actualPortMarkedLiteralTermSelection432 (s:Finset n)(C P:Op n)
    (hC:Commute (cutM s) C)(hCc:Commute (cutM sᶜ) C)
    (l:List n)(t:List (n⊕n))(ht:t∈actualPortShiftExpand432 s l)(α β k j r:ℕ)
    (hcharge:(l.filter fun i=>i∉s).length+r=(l.filter fun i=>i∈s).length+sᶜ.card)
    (hr:2*j≤r)(hn:actualPortBerezinLight432 (actualPortMarkedQuadTerm432 s C P α β k j t)≠0):
    (t.filter (actualPortRetainedUpper432 s)).length=0 ∧ β=0 ∧ 2*j=r ∧
      2*α=sᶜ.card ∧ (l.filter fun i=>i∈s).length+k=s.card:=by
  obtain ⟨hu,hv,hw⟩:=actualPortMarkedQuadDegrees432 s C P hC hCc l t ht α β k j
  obtain ⟨hm,_,_⟩:=actualPortShiftCount432 s l t ht
  exact actualPortMarkedChargeTerm432 _ _ _ sᶜ.card s.card r _ _ _ α β k (2*j) _
    (by simp [actualPortMarkedUpperSigma432]) (by simp [actualPortMarkedLowerSigma432])
    (by simp [actualPortMarkedLambda432]) hcharge hm hr hu hv hw hn
end
end Paper
#print axioms Paper.actualPortMarkedQuadDegrees432
#print axioms Paper.actualPortMarkedLiteralTermSelection432
