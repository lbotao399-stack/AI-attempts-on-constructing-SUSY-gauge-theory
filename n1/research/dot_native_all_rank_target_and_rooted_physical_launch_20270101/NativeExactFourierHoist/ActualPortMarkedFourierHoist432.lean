import ActualPortMarkedCarWord432
import ActualPortFockSubsetGrade432
import ActualPortMarkedLightHoist432
/-! The fixed upper sigma spectator and mixed Fourier Gaussian read only
the upper lambda occupation coefficient. Proved on every occupation
basis (including all zero modes), then linearly on actual Fock waves.
The scalar is one fixed reference orientation. -/
namespace Paper
open YM YM.CF YM.CF.Fock Matrix Finset
open scoped BigOperators InnerProductSpace
noncomputable section
variable {n:Type*}[Fintype n][LinearOrder n][LinearOrder (n⊕n)]
set_option maxHeartbeats 1200000
local instance : DecidableEq (n⊕n) := (inferInstance : LinearOrder (n⊕n)).toDecidableEq

def actualPortSigmaEmb432 : n↪(n⊕n):=⟨Sum.inl,Sum.inl_injective⟩
def actualPortLambdaEmb432 : n↪(n⊕n):=⟨Sum.inr,Sum.inr_injective⟩
def actualPortUpperSigma432(s:Finset n):Finset (n⊕n):=sᶜ.map (actualPortSigmaEmb432 (n:=n))
def actualPortLowerSigma432(s:Finset n):Finset (n⊕n):=s.map (actualPortSigmaEmb432 (n:=n))
def actualPortUpperLambda432(s:Finset n):Finset (n⊕n):=sᶜ.map (actualPortLambdaEmb432 (n:=n))

@[simp] theorem actualPortSigmaMem432(s:Finset n)(i:n):Sum.inl i∈s.map (actualPortSigmaEmb432 (n:=n))↔i∈s:=by simp [actualPortSigmaEmb432]
@[simp] theorem actualPortLambdaMem432(s:Finset n)(i:n):Sum.inr i∈s.map (actualPortLambdaEmb432 (n:=n))↔i∈s:=by simp [actualPortLambdaEmb432]
@[simp] theorem actualPortSigmaNotLambda432(s:Finset n)(i:n):Sum.inl i∉s.map (actualPortLambdaEmb432 (n:=n)):=by simp [actualPortLambdaEmb432]
@[simp] theorem actualPortLambdaNotSigma432(s:Finset n)(i:n):Sum.inr i∉s.map (actualPortSigmaEmb432 (n:=n)):=by simp [actualPortSigmaEmb432]

theorem actualPortUpperSigmaDeck432(s:Finset n):actualPortLightDeck432 (actualPortLambdaEmb432 (n:=n)) (actualPortUpperSigma432 s):=by
  constructor
  apply Finset.disjoint_left.mpr
  intro i hi hj
  rcases i with i|i
  · exact actualPortSigmaNotLambda432 univ i hi
  · exact actualPortLambdaNotSigma432 sᶜ i hj

theorem actualPortMixedUpperSupport432(J:Op n)(s:Finset n)
    (hLeft:∀i j,i∉s→J i j=0)(hRight:∀i j,j∉s→J i j=0):
    ∀i j,i∈actualPortUpperLambda432 s∨j∈actualPortUpperLambda432 s→actualPortCarFourierKernel432 J i j=0:=by
  intro i j h
  rcases i with i|i <;> rcases j with j|j
  · simp [actualPortCarFourierKernel432]
  · have hn:j∉s:=mem_compl.mp ((actualPortLambdaMem432 sᶜ j).mp (h.resolve_left (actualPortSigmaNotLambda432 sᶜ i)))
    simp [actualPortCarFourierKernel432,hRight _ _ hn]
  · have hn:i∉s:=mem_compl.mp ((actualPortLambdaMem432 sᶜ i).mp (h.resolve_right (actualPortSigmaNotLambda432 sᶜ j)))
    simp [actualPortCarFourierKernel432,hLeft _ _ hn]
  · simp [actualPortCarFourierKernel432]

theorem actualPortMixedSigmaGrade432(J:Op n)(s:Finset n)
    (hLeft:∀i j,i∉s→J i j=0)(hRight:∀i j,j∉s→J i j=0):
    ∀i j,actualPortCarFourierKernel432 J i j≠0→
      (if i∈actualPortLowerSigma432 s then 1 else 0)+(if j∈actualPortLowerSigma432 s then 1 else 0)=1:=by
  intro i j h
  rcases i with i|i <;> rcases j with j|j
  · simp [actualPortCarFourierKernel432] at h
  · have hi:i∈s:=by by_contra hn;apply h;simp [actualPortCarFourierKernel432,hLeft _ _ hn]
    change (if Sum.inl i∈s.map (actualPortSigmaEmb432 (n:=n)) then 1 else 0)+(if Sum.inr j∈s.map (actualPortSigmaEmb432 (n:=n)) then 1 else 0)=1
    rw [if_pos ((actualPortSigmaMem432 s i).mpr hi),if_neg (actualPortLambdaNotSigma432 s j),add_zero]
  · have hj:j∈s:=by by_contra hn;apply h;simp [actualPortCarFourierKernel432,hRight _ _ hn]
    change (if Sum.inr i∈s.map (actualPortSigmaEmb432 (n:=n)) then 1 else 0)+(if Sum.inl j∈s.map (actualPortSigmaEmb432 (n:=n)) then 1 else 0)=1
    rw [if_neg (actualPortLambdaNotSigma432 s i),if_pos ((actualPortSigmaMem432 s j).mpr hj),zero_add]
  · simp [actualPortCarFourierKernel432] at h

def actualPortLowerLambda432(s:Finset n):Finset (n⊕n):=s.map (actualPortLambdaEmb432 (n:=n))

theorem actualPortMixedLambdaGrade432(J:Op n)(s:Finset n)
    (hLeft:∀i j,i∉s→J i j=0)(hRight:∀i j,j∉s→J i j=0):
    ∀i j,actualPortCarFourierKernel432 J i j≠0→
      (if i∈actualPortLowerLambda432 s then 1 else 0)+(if j∈actualPortLowerLambda432 s then 1 else 0)=1:=by
  intro i j h
  rcases i with i|i <;> rcases j with j|j
  · simp [actualPortCarFourierKernel432] at h
  · have hj:j∈s:=by by_contra hn;apply h;simp [actualPortCarFourierKernel432,hRight _ _ hn]
    change (if Sum.inl i∈s.map (actualPortLambdaEmb432 (n:=n)) then 1 else 0)+(if Sum.inr j∈s.map (actualPortLambdaEmb432 (n:=n)) then 1 else 0)=1
    rw [if_neg (actualPortSigmaNotLambda432 s i),if_pos ((actualPortLambdaMem432 s j).mpr hj),zero_add]
  · have hi:i∈s:=by by_contra hn;apply h;simp [actualPortCarFourierKernel432,hLeft _ _ hn]
    change (if Sum.inr i∈s.map (actualPortLambdaEmb432 (n:=n)) then 1 else 0)+(if Sum.inl j∈s.map (actualPortLambdaEmb432 (n:=n)) then 1 else 0)=1
    rw [if_pos ((actualPortLambdaMem432 s i).mpr hi),if_neg (actualPortSigmaNotLambda432 s j),add_zero]
  · simp [actualPortCarFourierKernel432] at h

theorem actualPortFogLambdaInter432(s t A:Finset n):
    actualPortLightFog432 (actualPortLambdaEmb432 (n:=n)) (actualPortUpperSigma432 s) t ∩
      A.map (actualPortLambdaEmb432 (n:=n))=(t∩A).map (actualPortLambdaEmb432 (n:=n)):=by
  ext i
  rcases i with i|i
  · simp only [mem_inter,actualPortSigmaNotLambda432,and_false]
  · simp only [actualPortLightFog432,actualPortUpperSigma432,mem_inter,mem_union,
      actualPortLambdaMem432,actualPortLambdaNotSigma432,false_or]

theorem actualPortFogLowerSigmaZero432(s t:Finset n):
    actualPortLightFog432 (actualPortLambdaEmb432 (n:=n)) (actualPortUpperSigma432 s) t ∩ actualPortLowerSigma432 s=∅:=by
  ext i
  rcases i with i|i
  · simp only [actualPortLightFog432,actualPortUpperSigma432,actualPortLowerSigma432,mem_inter,mem_union,
      actualPortSigmaMem432,actualPortSigmaNotLambda432,or_false,mem_compl,notMem_empty,iff_false]
    exact fun h=>h.1 h.2
  · simp only [actualPortLowerSigma432,mem_inter,actualPortLambdaNotSigma432,and_false,notMem_empty]

theorem actualPortHoistLowerSigmaGrade432(s t:Finset n):
    actualPortFockSubsetGrade432 (actualPortLowerSigma432 s) 0
      (actualPortLightHoist432 (actualPortLambdaEmb432 (n:=n)) (actualPortUpperSigma432 s) (basisKet t)):=by
  obtain ⟨c,hc,hcf⟩:=actualPortLightKnotW432 (actualPortLambdaEmb432 (n:=n)) (actualPortUpperSigma432 s) (actualPortUpperSigmaDeck432 s) t
  rw [actualPortLightHoops432,hcf]
  have h:=actualPortFockSubsetSMul432 (actualPortLowerSigma432 s)
      (actualPortFockSubsetBasis432 _ (actualPortLightFog432 (actualPortLambdaEmb432 (n:=n)) (actualPortUpperSigma432 s) t)) c
  simpa only [actualPortFogLowerSigmaZero432,Finset.card_empty] using h

theorem actualPortHoistLambdaGrade432(s t A:Finset n):
    actualPortFockSubsetGrade432 (A.map (actualPortLambdaEmb432 (n:=n))) (t∩A).card
      (actualPortLightHoist432 (actualPortLambdaEmb432 (n:=n)) (actualPortUpperSigma432 s) (basisKet t)):=by
  obtain ⟨c,hc,hcf⟩:=actualPortLightKnotW432 (actualPortLambdaEmb432 (n:=n)) (actualPortUpperSigma432 s) (actualPortUpperSigmaDeck432 s) t
  rw [actualPortLightHoops432,hcf]
  have h:=actualPortFockSubsetSMul432 (A.map (actualPortLambdaEmb432 (n:=n)))
      (actualPortFockSubsetBasis432 _ (actualPortLightFog432 (actualPortLambdaEmb432 (n:=n)) (actualPortUpperSigma432 s) t)) c
  simpa only [actualPortFogLambdaInter432,Finset.card_map] using h

theorem actualPortHoistBasisFourierZero432(J:Op n)(s t:Finset n)
    (hLeft:∀i j,i∉s→J i j=0)(hRight:∀i j,j∉s→J i j=0)(hne:t≠sᶜ):
    actualPortPairPolyTop432 (actualPortCarFourierKernel432 J)
      (actualPortLightHoist432 (actualPortLambdaEmb432 (n:=n)) (actualPortUpperSigma432 s) (basisKet t))=0:=by
  let K:=actualPortCarFourierKernel432 J
  let w:=actualPortLightHoist432 (actualPortLambdaEmb432 (n:=n)) (actualPortUpperSigma432 s) (basisKet t)
  change actualPortPairPolyTop432 K w=0
  unfold actualPortPairPolyTop432 actualPortPairPolyOperator432
  rw [act_sum,WithLp.ofLp_sum,Finset.sum_apply]
  apply Finset.sum_eq_zero
  intro k hk
  rw [act_smul,WithLp.ofLp_smul,Pi.smul_apply]
  by_cases hu:sᶜ⊆t
  · by_cases hks:k=s.card
    · have hpos:0<(t∩s).card:=by
        by_contra hn
        have he:t∩s=∅:=card_eq_zero.mp (by omega)
        have hts:t⊆sᶜ:=by
          intro i hi
          apply mem_compl.mpr
          intro hj
          have :i∈t∩s:=mem_inter.mpr ⟨hi,hj⟩
          rw [he] at this
          exact notMem_empty _ this
        exact hne (Subset.antisymm hts hu)
      have hg:=actualPortFockSubsetCouplPow432 (actualPortLowerLambda432 s) K 1
        (actualPortMixedLambdaGrade432 J s hLeft hRight) (actualPortHoistLambdaGrade432 s t s) k
      have hz:(univ∩actualPortLowerLambda432 s).card≠(t∩s).card+k*1:=by
        simp only [univ_inter,actualPortLowerLambda432,Finset.card_map, mul_one]
        omega
      rw [hg univ hz,smul_zero]
    · have hg:=actualPortFockSubsetCouplPow432 (actualPortLowerSigma432 s) K 1
        (actualPortMixedSigmaGrade432 J s hLeft hRight) (actualPortHoistLowerSigmaGrade432 s t) k
      have hz:(univ∩actualPortLowerSigma432 s).card≠0+k*1:=by
        simp only [univ_inter,actualPortLowerSigma432,Finset.card_map,zero_add,mul_one]
        exact Ne.symm hks
      rw [hg univ hz,smul_zero]
  · have hlt:(t∩sᶜ).card<sᶜ.card:=card_lt_card (Finset.ssubset_iff_subset_ne.mpr
      ⟨Finset.inter_subset_right,fun he=>hu (by rw [←he];exact Finset.inter_subset_left)⟩)
    have hK:∀i j,K i j≠0→(if i∈actualPortUpperLambda432 s then 1 else 0)+(if j∈actualPortUpperLambda432 s then 1 else 0)=0:=by
      intro i j h
      have hi:i∉actualPortUpperLambda432 s:=fun h0=>h (actualPortMixedUpperSupport432 J s hLeft hRight i j (Or.inl h0))
      have hj:j∉actualPortUpperLambda432 s:=fun h0=>h (actualPortMixedUpperSupport432 J s hLeft hRight i j (Or.inr h0))
      simp [hi,hj]
    have hg:=actualPortFockSubsetCouplPow432 (actualPortUpperLambda432 s) K 0 hK
      (actualPortHoistLambdaGrade432 s t sᶜ) k
    have hz:(univ∩actualPortUpperLambda432 s).card≠(t∩sᶜ).card+k*0:=by
      simp only [univ_inter,actualPortUpperLambda432,Finset.card_map,mul_zero,add_zero]
      exact Ne.symm (ne_of_lt hlt)
    rw [hg univ hz,smul_zero]

theorem actualPortFourierHoistCoefficient432(J:Op n)(s:Finset n)
    (hLeft:∀i j,i∉s→J i j=0)(hRight:∀i j,j∉s→J i j=0)(w:Wave n):
    let K:=actualPortCarFourierKernel432 J
    let H:=actualPortLightHoist432 (actualPortLambdaEmb432 (n:=n)) (actualPortUpperSigma432 s)
    actualPortPairPolyTop432 K (H w)=w.ofLp sᶜ*actualPortPairPolyTop432 K (H (basisKet sᶜ)):=by
  intro K H
  let F:Wave n→ₗ[ℂ]ℂ:=(actualPortCarTopLM432 K).comp H.toLinearMap
  change F w=w.ofLp sᶜ*F (basisKet sᶜ)
  nth_rw 1 [←basis_expand w]
  rw [map_sum]
  simp_rw [map_smul,smul_eq_mul]
  rw [Finset.sum_eq_single sᶜ]
  · intro t ht hn
    change w.ofLp t*actualPortPairPolyTop432 K (H (basisKet t))=0
    rw [actualPortHoistBasisFourierZero432 J s t hLeft hRight hn,mul_zero]
  · simp
end
end Paper
#print axioms Paper.actualPortMixedSigmaGrade432
#print axioms Paper.actualPortHoistBasisFourierZero432
#print axioms Paper.actualPortFourierHoistCoefficient432
