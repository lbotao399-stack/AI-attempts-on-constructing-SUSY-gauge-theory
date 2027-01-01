import ActualPortMarkedAuxCore432
import ActualPortMarkedFourierHoist432
import ActualPortMarkedLightHoist432
import ActualPortMarkedProjectedRank432

/-! Exact body from ActualPortMarkedHoistWord432.lean; imports merged/rebound only. -/
/-! Exact old one-Fock versus doubled source Fourier operator words.
The fixed upper sigma spectator is transported by the literal actualPortLightHoist432,
which intertwines all creation and annihilation operators. -/
namespace Paper
open YM YM.CF YM.CF.Fock Matrix Finset
noncomputable section
variable {n:Type*}[Fintype n][LinearOrder n][LinearOrder (n⊕n)]
set_option maxHeartbeats 700000

def actualPortNativeFourierOp432 (s:Finset n)(J:Op n)(i:n):FC n:=
  if i∈s then -(∑r,J i r•takeF r) else put i

def actualPortNativeFourierWord432 (s:Finset n)(J:Op n)(l:List n):FC n:=
  (l.map (actualPortNativeFourierOp432 s J)).prod

theorem actualPortMarkedHoistOp432 (s:Finset n)(J:Op n)(i:n)(w:Wave n):
    let f:=actualPortLambdaEmb432 (n:=n)
    let S:=actualPortUpperSigma432 s
    let H:=actualPortLightHoist432 f S
    H (acts (actualPortNativeFourierOp432 s J i) w)=acts (actualPortMarkedFourierOp432 s J i) (H w):=by
  intro f S H
  by_cases hi:i∈s
  · unfold actualPortNativeFourierOp432 actualPortMarkedFourierOp432
    rw [if_pos hi,if_pos hi,act_neg,map_neg,act_neg,act_sum,act_sum,map_sum]
    simp only [act_smul,map_smul]
    apply congrArg Neg.neg
    apply sum_congr rfl
    intro r hr
    simp only [ContinuousLinearMap.smul_apply,map_smul]
    exact congrArg (fun a:Wave (n⊕n)=>J i r•a) (actualPortLightHoist_t432 f S (actualPortUpperSigmaDeck432 s) r w)
  · unfold actualPortNativeFourierOp432 actualPortMarkedFourierOp432
    rw [if_neg hi,if_neg hi]
    exact actualPortLightHoist_put432 f S i w

theorem actualPortMarkedHoistWord432 (s:Finset n)(J:Op n)(l:List n)(w:Wave n):
    let H:=actualPortLightHoist432 (actualPortLambdaEmb432 (n:=n)) (actualPortUpperSigma432 s)
    H (acts (actualPortNativeFourierWord432 s J l) w)=acts (actualPortMarkedFourierWord432 s J l) (H w):=by
  intro H
  induction l generalizing w with
  | nil => simp [actualPortNativeFourierWord432,actualPortMarkedFourierWord432]
  | cons i l ih =>
    change H (acts (actualPortNativeFourierOp432 s J i*actualPortNativeFourierWord432 s J l) w)=
      acts (actualPortMarkedFourierOp432 s J i*actualPortMarkedFourierWord432 s J l) (H w)
    rw [act_mul,actualPortMarkedHoistOp432,ih,act_mul]

theorem actualPortMarkedHoistTransfer432 (s:Finset n)(J:Op n)(hJ:Jᵀ= -J)(hSq:J*J= -cutM s)
    (hLeft:∀i j,i∉s→J i j=0)(hRight:∀i j,j∉s→J i j=0)(l:List n)(w:Wave n):
    let K:=actualPortCarFourierKernel432 J
    let H:=actualPortLightHoist432 (actualPortLambdaEmb432 (n:=n)) (actualPortUpperSigma432 s)
    actualPortPairPolyTop432 K (acts (actualPortMarkedRawWord432 s l) (H w))=
      (acts (actualPortNativeFourierWord432 s J l) w).ofLp sᶜ * actualPortPairPolyTop432 K (H (basisKet sᶜ)):=by
  intro K H
  rw [actualPortMarkedCarWord432 s J hJ hSq hRight,←actualPortMarkedHoistWord432,
    actualPortFourierHoistCoefficient432 J s hLeft hRight]
end
end Paper
#print axioms Paper.actualPortMarkedHoistOp432
#print axioms Paper.actualPortMarkedHoistWord432
#print axioms Paper.actualPortMarkedHoistTransfer432
set_option autoImplicit true


/-! Exact body from ActualPortMarkedHoistPair432.lean; imports merged/rebound only. -/
/-! Actual lambda pair polynomial acts through the same finite Fock
actualPortLightHoist432. The proof uses all original coupl factors, not a Gaussian inverse
or representative occupation. -/
namespace Paper
open YM YM.CF YM.CF.Fock Matrix Finset
noncomputable section
variable {n:Type*}[Fintype n][LinearOrder n][LinearOrder (n⊕n)]
set_option maxHeartbeats 700000
local instance : DecidableEq (n⊕n) := (inferInstance : LinearOrder (n⊕n)).toDecidableEq

theorem actualPortMarkedHoistCoupl432 (S:Finset (n⊕n))(C:Op n)(w:Wave n):
    let H:=actualPortLightHoist432 ((⟨Sum.inr,Sum.inr_injective⟩:n↪(n⊕n))) S
    H (acts (coupl C) w)=acts (coupl (fromBlocks 0 0 0 C)) (H w):=by
  intro H
  have hh:∀i j:n,H (acts (C i j•(put i*put j)) w)=
      acts (C i j•(put (Sum.inr i:n⊕n)*put (Sum.inr j:n⊕n))) (H w):=by
    intro i j
    rw [act_smul,map_smul,act_smul,act_mul,act_mul,actualPortLightHoist_put432,actualPortLightHoist_put432]
    rfl
  unfold coupl squareP
  rw [act_smul,map_smul,act_smul,act_sum,map_sum,act_sum]
  apply congrArg (fun z:Wave (n⊕n)=>(2:ℂ)⁻¹•z)
  simp_rw [act_sum,map_sum]
  simp only [Fintype.sum_sum_type,fromBlocks_apply₁₁,fromBlocks_apply₁₂,fromBlocks_apply₂₁,fromBlocks_apply₂₂,Matrix.zero_apply,
    zero_smul,act_zero,Finset.sum_const_zero,add_zero,zero_add]
  apply sum_congr rfl
  intro i hi
  apply sum_congr rfl
  intro j hj
  exact hh i j

theorem actualPortMarkedHoistCouplPow432 (S:Finset (n⊕n))(C:Op n)(k:ℕ)(w:Wave n):
    let H:=actualPortLightHoist432 ((⟨Sum.inr,Sum.inr_injective⟩:n↪(n⊕n))) S
    H (acts (coupl C^k) w)=acts (coupl (fromBlocks 0 0 0 C)^k) (H w):=by
  intro H
  induction k generalizing w with
  | zero => simp
  | succ k ih => rw [pow_succ',pow_succ',act_mul,actualPortMarkedHoistCoupl432,ih,act_mul]

end
end Paper
#print axioms Paper.actualPortMarkedHoistCoupl432
#print axioms Paper.actualPortMarkedHoistCouplPow432
set_option autoImplicit true


/-! Exact body from ActualPortMarkedLambdaRankHoist432.lean; imports merged/rebound only. -/
/-! Full homogeneous lambda polynomial in doubled variables applied to
the exact upper spectator equals the hoisted occupied conjugate wave.
The two finite truncations agree because the selected rank is bounded
by the original one-particle dimension. -/
namespace Paper
open YM YM.CF YM.CF.Fock Matrix Finset
noncomputable section
variable {n:Type*}[Fintype n][LinearOrder n][LinearOrder (n⊕n)]
set_option maxHeartbeats 700000
local instance : DecidableEq (n⊕n) := (inferInstance : LinearOrder (n⊕n)).toDecidableEq

def actualPortMarkedLambdaHom432 (C P:Op n)(r:ℕ):actualPortGrass432 (n⊕n):=
  ∑j∈range (Fintype.card (n⊕n)+1) with j*2=r,(j.factorial:ℂ)⁻¹•actualPortGrassForm432 (fromBlocks 0 0 0 (C*P):Op (n⊕n))^j

theorem actualPortMarkedNativeRankSum432 (P C:Op n)(hP:IsStarProjection P)(hCr:cc C=C)(hPC:P*C=C*cc P)
    (r:ℕ)(hr:P.trace=(r:ℂ))(hcap:r≤Fintype.card n):
    ∑ j∈range (Fintype.card (n⊕n)+1) with j*2=r,(j.factorial:ℂ)⁻¹•acts (coupl (C*P)^j) (vacuum n)=filled (cc P) C:=by
  have h:=actualPortCPTopFilled432 P C hP hCr hPC r hr hcap
  rw [map_sum] at h
  simp_rw [apply_ite, map_smul, map_zero,actualPortCreationVacFormPower432] at h
  rw [←h,sum_filter]
  symm
  apply sum_subset (range_mono (by simp [Fintype.card_sum]))
  intro j hj hnot
  rw [if_neg]
  intro he
  exact hnot (mem_range.mpr (by omega))

theorem actualPortCreationScalarPower432 {m:Type*}[Fintype m][LinearOrder m]
    (A:Op m)(a:ℂ)(k:ℕ):actualPortCreationAlg432 (a•actualPortGrassForm432 A^k)=a•coupl A^k:=by
  rw [map_smul,map_pow,actualPortCreationForm432]

theorem actualPortMarkedLambdaRankHoist432 (P C:Op n)(hP:IsStarProjection P)(hCr:cc C=C)(hPC:P*C=C*cc P)
    (r:ℕ)(hr:P.trace=(r:ℂ))(hcap:r≤Fintype.card n)(S:Finset (n⊕n)):
    acts (actualPortCreationAlg432 (actualPortMarkedLambdaHom432 C P r)) (basisKet S)=
      actualPortLightHoist432 (⟨Sum.inr,Sum.inr_injective⟩:n↪(n⊕n)) S (filled (cc P) C):=by
  rw [←actualPortMarkedNativeRankSum432 P C hP hCr hPC r hr hcap,map_sum]
  unfold actualPortMarkedLambdaHom432
  rw [map_sum,act_sum]
  apply sum_congr rfl
  intro j hj
  let H:=actualPortLightHoist432 (⟨Sum.inr,Sum.inr_injective⟩:n↪(n⊕n)) S
  have hv:H (vacuum n)=basisKet S:=by
    change actualPortLightHoist432 _ _ (basisKet (∅:Finset n))=_
    rw [actualPortLightHoops432,actualPortLightKnot_empty432]
  calc
    _=(j.factorial:ℂ)⁻¹•acts (coupl (fromBlocks 0 0 0 (C*P):Op (n⊕n))^j) (basisKet S):=by
      rw [actualPortCreationScalarPower432,act_smul]
    _=(j.factorial:ℂ)⁻¹•H (acts (coupl (C*P)^j) (vacuum n)):=by
      rw [actualPortMarkedHoistCouplPow432,hv]
    _=_:=by rw [map_smul]
end
end Paper
#print axioms Paper.actualPortMarkedNativeRankSum432
#print axioms Paper.actualPortMarkedLambdaRankHoist432
set_option autoImplicit true


/-! Exact body from ActualPortMarkedIntegerGrade432.lean; imports merged/rebound only. -/
/-! Charge mismatch is exactly zero in the original finite Fock word.
Integer occupation degree permits arbitrary words through vacuum or
full occupancy without a natural-number subtraction assumption. -/
namespace Paper
open YM YM.CF YM.CF.Fock Matrix Finset
noncomputable section
variable {n:Type*}[Fintype n][LinearOrder n][LinearOrder (n⊕n)]
set_option maxHeartbeats 700000

def actualPortIntGrade432 (d:ℤ)(w:Wave n):Prop:=∀t:Finset n,(t.card:ℤ)≠d→w.ofLp t=0

theorem actualPortIntGradePut432 (i:n)(d:ℤ)(w:Wave n)(hw:actualPortIntGrade432 d w):
    actualPortIntGrade432 (d+1) (acts (put i) w):=by
  intro t ht
  rw [put_row]
  split_ifs with hi
  · rw [hw _ (by rw [card_erase_of_mem hi];have hpos:=card_pos.mpr ⟨i,hi⟩;omega),mul_zero]
  · rfl

theorem actualPortIntGradeTake432 (i:n)(d:ℤ)(w:Wave n)(hw:actualPortIntGrade432 d w):
    actualPortIntGrade432 (d-1) (acts (takeF i) w):=by
  intro t ht
  rw [take_row]
  split_ifs with hi
  · rfl
  · rw [hw _ (by rw [card_insert_of_notMem hi];omega),mul_zero]

theorem actualPortIntGradeFourierOp432 (s:Finset n)(J:Op n)(i:n)(d:ℤ)(w:Wave n)(hw:actualPortIntGrade432 d w):
    actualPortIntGrade432 (d+(if i∈s then -1 else 1)) (acts (actualPortNativeFourierOp432 s J i) w):=by
  unfold actualPortNativeFourierOp432
  by_cases hi:i∈s
  · intro t ht
    rw [if_pos hi,act_neg,act_sum,WithLp.ofLp_neg,Pi.neg_apply,WithLp.ofLp_sum,Finset.sum_apply]
    simp only [act_smul,WithLp.ofLp_smul,Pi.smul_apply]
    have hzero:∀r:n,(acts (takeF r) w).ofLp t=0:=fun r=>actualPortIntGradeTake432 r d w hw t (by simpa [hi,sub_eq_add_neg] using ht)
    simp [hzero]
  · rw [if_neg hi,if_neg hi]
    exact actualPortIntGradePut432 i d w hw

theorem actualPortIntGradeFourierWord432 (s:Finset n)(J:Op n)(l:List n)(d:ℤ)(w:Wave n)(hw:actualPortIntGrade432 d w):
    actualPortIntGrade432 (d+(l.filter fun i=>i∉s).length-(l.filter fun i=>i∈s).length)
      (acts (actualPortNativeFourierWord432 s J l) w):=by
  induction l with
  | nil => simpa [actualPortNativeFourierWord432] using hw
  | cons i l ih =>
    change actualPortIntGrade432 _ (acts (actualPortNativeFourierOp432 s J i*actualPortNativeFourierWord432 s J l) w)
    rw [act_mul]
    have h:=actualPortIntGradeFourierOp432 s J i _ _ ih
    by_cases hi:i∈s
    · simp only [if_pos hi,List.filter_cons,hi,not_true_eq_false,decide_false,decide_true,if_true,Bool.false_eq_true,if_false,List.length_cons,Int.natCast_succ] at h ⊢
      convert h using 1 <;> ring
    · simp only [if_neg hi,List.filter_cons,hi,not_false_eq_true,decide_false,decide_true,if_true,Bool.false_eq_true,if_false,List.length_cons,Int.natCast_succ] at h ⊢
      convert h using 1 <;> ring

theorem actualPortIntGradeFilled432 (P C:Op n)(hP:IsStarProjection P)(r:ℕ)(hr:P.trace=(r:ℂ))(hcap:r≤Fintype.card n):
    actualPortIntGrade432 (r:ℤ) (filled P C):=by
  intro t ht
  unfold filled
  rw [actualPortLineIsGradeQuant432 P hP r hr hcap,act_mul,selector,cut_apply,if_neg (by simpa using ht)]
end
end Paper
#print axioms Paper.actualPortIntGradePut432
#print axioms Paper.actualPortIntGradeTake432
#print axioms Paper.actualPortIntGradeFourierWord432
#print axioms Paper.actualPortIntGradeFilled432
set_option autoImplicit true


/-! Exact body from ActualPortMarkedUpperSpectator432.lean; imports merged/rebound only. -/
/-! Upper-sigma retained Gaussian rank term is exactly a fixed scalar
times the actual upper spectator occupation. The scalar is evaluated
from the same constant charge and can be fixed by the unmarked reference. -/
namespace Paper
open YM YM.CF YM.CF.Fock Matrix Finset
noncomputable section
variable {n:Type*}[Fintype n][LinearOrder n][LinearOrder (n⊕n)]
set_option maxHeartbeats 700000
local instance : DecidableEq (n⊕n) := (inferInstance : LinearOrder (n⊕n)).toDecidableEq

def actualPortMarkedUpperWave432 (s:Finset n)(C:Op n):Wave (n⊕n):=
  ∑ k∈range (Fintype.card (n⊕n)+1),if k*2=sᶜ.card then (k.factorial:ℂ)⁻¹ •
       acts (coupl (fromBlocks (-(C*cutM sᶜ)) 0 0 0:Op (n⊕n))^k) (vacuum _) else 0

theorem actualPortMarkedUpperSpectator432 (s:Finset n)(C:Op n)(hC:Commute (cutM sᶜ) C):
    actualPortMarkedUpperWave432 s C=(actualPortMarkedUpperWave432 s C).ofLp (actualPortUpperSigma432 s) • basisKet (actualPortUpperSigma432 s):=by
  let S:=actualPortUpperSigma432 s
  let M:Op (n⊕n):=fromBlocks (-(C*cutM sᶜ)) 0 0 0
  have hSc:S.card=sᶜ.card:=by
    unfold S actualPortUpperSigma432
    exact Finset.card_map _
  have hM:∀i j,M i j≠0→(if i∈S then 1 else 0)+(if j∈S then 1 else 0)=2:=by
    intro i j h
    rcases i with i|i <;> rcases j with j|j <;> simp [M] at h
    obtain ⟨hi,hj⟩:=actualPortMarkedCutSupported432 sᶜ C hC i j h
    change (if Sum.inl i∈sᶜ.map (actualPortSigmaEmb432 (n:=n)) then 1 else 0)+(if Sum.inl j∈sᶜ.map (actualPortSigmaEmb432 (n:=n)) then 1 else 0)=2
    rw [if_pos ((actualPortSigmaMem432 sᶜ i).mpr hi),if_pos ((actualPortSigmaMem432 sᶜ j).mpr hj)]
  apply PiLp.ext
  intro t
  by_cases ht:t=S
  · subst t; simp [S,basisKet]
  · have hzero:(actualPortMarkedUpperWave432 s C).ofLp t=0:=by
      unfold actualPortMarkedUpperWave432
      rw [WithLp.ofLp_sum,Finset.sum_apply]
      apply Finset.sum_eq_zero
      intro k hk
      by_cases h:k*2=sᶜ.card
      · rw [if_pos h,WithLp.ofLp_smul,Pi.smul_apply]
        change (k.factorial:ℂ)⁻¹*((acts (coupl M^k) (vacuum (n⊕n))).ofLp t)=0
        by_cases htcard:t.card=2*k
        · have hsub:(t∩S).card≠0+k*2:=by
            intro he
            have hh:t∩S=t:=Finset.eq_of_subset_of_card_le (Finset.inter_subset_left) (by omega)
            have hts:t⊆S:=by rw [←hh];exact Finset.inter_subset_right
            exact ht (Finset.eq_of_subset_of_card_le hts (by rw [hSc];omega))
          have hv:actualPortFockSubsetGrade432 S 0 (vacuum (n⊕n)):=by simpa [vacuum] using actualPortFockSubsetBasis432 S (∅:Finset (n⊕n))
          rw [actualPortFockSubsetCouplPow432 S M 2 hM hv k t hsub,mul_zero]
        · rw [pow_degree _ _ t (by omega),mul_zero]
      · rw [if_neg h];rfl
    rw [hzero,WithLp.ofLp_smul,Pi.smul_apply,basis_apply,if_neg ht,smul_zero]
end
end Paper
#print axioms Paper.actualPortMarkedUpperSpectator432
set_option autoImplicit true


/-! Exact body from ActualPortMarkedUpperHom432.lean; imports merged/rebound only. -/
/-! Upper homogeneous Gaussian as a literal exterior element. Its
vacuum image is the fixed upper spectator, including its actual
orientation coefficient. -/
namespace Paper
open YM YM.CF YM.CF.Fock Matrix Finset
noncomputable section
variable {n:Type*}[Fintype n][LinearOrder n][LinearOrder (n⊕n)]
set_option maxHeartbeats 500000
local instance : DecidableEq (n⊕n) := (inferInstance : LinearOrder (n⊕n)).toDecidableEq

def actualPortMarkedUpperHom432 (s:Finset n)(C:Op n):actualPortGrass432 (n⊕n):=
    ∑α∈range (Fintype.card (n⊕n)+1) with α*2=sᶜ.card,(α.factorial:ℂ)⁻¹•
      actualPortGrassForm432 (fromBlocks (-(C*cutM sᶜ)) 0 0 0:Op (n⊕n))^α

theorem actualPortMarkedUpperHomVac432 (s:Finset n)(C:Op n):
    actualPortCreationVac432 (actualPortMarkedUpperHom432 s C)=actualPortMarkedUpperWave432 s C:=by
  unfold actualPortMarkedUpperHom432 actualPortMarkedUpperWave432
  rw [map_sum,sum_filter]
  apply sum_congr rfl
  intro k hk
  split_ifs <;> simp [actualPortCreationVacFormPower432]

theorem actualPortMarkedUpperHomSpectator432 (s:Finset n)(C:Op n)(hC:Commute (cutM sᶜ) C):
    actualPortCreationVac432 (actualPortMarkedUpperHom432 s C)=
      (actualPortMarkedUpperWave432 s C).ofLp (actualPortUpperSigma432 s)•basisKet (actualPortUpperSigma432 s):=by
  calc
    _=actualPortMarkedUpperWave432 s C:=actualPortMarkedUpperHomVac432 s C
    _=_:=actualPortMarkedUpperSpectator432 s C hC
end
end Paper
#print axioms Paper.actualPortMarkedUpperHomVac432
#print axioms Paper.actualPortMarkedUpperHomSpectator432
set_option autoImplicit true


/-! Exact body from ActualPortMarkedNativeReaderBasis432.lean; imports merged/rebound only. -/
/-! Inverse of the physical lower Fourier source rotation in the
original one-Fock reader coordinates. For real constant charge, the
explicit inverse has the same coefficients under source conjugation. -/
namespace Paper
open YM YM.CF YM.CF.Fock Matrix Finset
noncomputable section
variable {n:Type*}[Fintype n][LinearOrder n][LinearOrder (n⊕n)]
set_option maxHeartbeats 500000

theorem actualPortNativeLowerReaderInverse432(s:Finset n)(J:Op n)(hSq:J*J= -cutM s)
    (hSupport:∀i r,r∉s→J i r=0)(q:n)(hq:q∈s):
    -(∑r,J q r•actualPortNativeFourierOp432 s J r)= -takeF q:=by
  have hterm:∀r,J q r•actualPortNativeFourierOp432 s J r=J q r• (-(∑t,J r t•takeF t)):=by
    intro r
    by_cases hr:r∈s
    · rw [actualPortNativeFourierOp432,if_pos hr]
    · rw [hSupport q r hr,zero_smul,zero_smul]
  simp_rw [hterm,smul_neg,Finset.sum_neg_distrib,neg_neg,Finset.smul_sum,smul_smul]
  rw [Finset.sum_comm]
  simp only [←Finset.sum_smul,←Matrix.mul_apply,hSq,Matrix.neg_apply,cutM,Matrix.diagonal_apply,ite_smul,neg_smul,zero_smul,one_smul]
  simp [hq]
end
end Paper
#print axioms Paper.actualPortNativeLowerReaderInverse432
set_option autoImplicit true
