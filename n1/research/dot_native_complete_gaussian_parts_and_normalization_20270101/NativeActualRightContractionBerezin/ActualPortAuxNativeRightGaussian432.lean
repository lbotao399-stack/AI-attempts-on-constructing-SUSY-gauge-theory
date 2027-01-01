import ActualPortAuxContactNativeCore432
import ActualPortGrassmannEvenGaussian432
import ActualPortGrassmannCongruence432
import ActualPortBerezinCovariance432

/-! Native exact right-contraction Gaussian algebra. The derivative
convention is the original Paper.Duality convention, with Berezin
covariance and finite nilpotence proved on the same actual exterior
basis; no named hparts callback is needed. -/
namespace Paper
open YM YM.CF Matrix Module CliffordAlgebra Finset
noncomputable section
set_option maxHeartbeats 1000000
variable {n:Type*}[Fintype n][LinearOrder n]

theorem actualPortAuxWordKill432 {p:n}{l:List n}(h:p∈l):
    actualPortAuxWord432 l*actualPortGrassGen432 p=0:=by
  obtain ⟨a,b,rfl⟩:=List.append_of_mem h
  have e:actualPortAuxWord432 (a++p::b)=actualPortAuxWord432 a*(actualPortGrassGen432 p*actualPortAuxWord432 b):=by
    simp [actualPortAuxWord432]
  rw [e,mul_assoc,mul_assoc,actualPortAuxWordSwap432,mul_smul_comm,
    ←mul_assoc (actualPortGrassGen432 p),actualPortAuxGenSq432,zero_mul,smul_zero,mul_zero]

theorem actualPortAuxWordRepeat432 {l:List n}(h:¬l.Nodup):
    actualPortAuxWord432 l=0:=by
  induction l using List.reverseRecOn with
  | nil=>exact absurd List.nodup_nil h
  | append_singleton l q ih=>
    rw [actualPortAuxWordAppend432,actualPortAuxWordSingle432]
    by_cases d:l.Nodup
    · by_cases hm:q∈l
      · exact actualPortAuxWordKill432 hm
      · exact absurd (List.nodup_append.mpr ⟨d,List.nodup_singleton q,
          fun a ha b hb e=>hm (by rw [←List.mem_singleton.mp hb,←e];exact ha)⟩) h
    · rw [ih d,zero_mul]

def actualPortAuxDegreeWords432(k:ℕ):Submodule ℂ (actualPortGrass432 n):=
  Submodule.span ℂ {z | ∃l:List n,l.length=k ∧ z=actualPortAuxWord432 l}

theorem actualPortAuxFormPowerDegree432 (M:Op n)(k:ℕ):
    actualPortGrassForm432 M^k∈actualPortAuxDegreeWords432 (2*k):=by
  induction k with
  | zero=>
    apply Submodule.subset_span
    exact ⟨[],rfl,by simp [actualPortAuxWord432]⟩
  | succ k ih=>
    rw [pow_succ]
    refine Submodule.span_induction (p:=fun z _=>z*actualPortGrassForm432 M∈_) ?_
      (by simp) (fun a b _ _ ha hb=>by rw [add_mul];exact Submodule.add_mem _ ha hb)
      (fun c a _ ha=>by rw [smul_mul_assoc];exact Submodule.smul_mem _ _ ha) ih
    rintro z ⟨l,hl,rfl⟩
    unfold actualPortGrassForm432
    rw [mul_smul_comm]
    apply Submodule.smul_mem
    rw [Finset.mul_sum]
    apply Submodule.sum_mem
    intro i hi
    rw [Finset.mul_sum]
    apply Submodule.sum_mem
    intro j hj
    rw [mul_smul_comm]
    apply Submodule.smul_mem
    apply Submodule.subset_span
    refine ⟨l++[i,j],by simp [hl];omega,?_⟩
    simp [actualPortAuxWord432,mul_assoc]

theorem actualPortAuxFormPowerZero432(M:Op n):
    actualPortGrassForm432 M^(Fintype.card n+1)=0:=by
  have h:=actualPortAuxFormPowerDegree432 M (Fintype.card n+1)
  have s:{z:actualPortGrass432 n|∃l:List n,l.length=2*(Fintype.card n+1) ∧ z=actualPortAuxWord432 l}⊆{0}:=by
    rintro _ ⟨l,hl,rfl⟩
    have hn:¬l.Nodup:=by intro hd;have :=List.Nodup.length_le_card hd;omega
    simpa using actualPortAuxWordRepeat432 hn
  exact by simpa using Submodule.span_mono s h

theorem actualPortAuxVectorGen432(v:n→ℂ):
    (ExteriorAlgebra.ι ℂ v:actualPortGrass432 n)=∑p,v p•actualPortGrassGen432 p:=by
  conv_lhs=>rw [show v=∑p,v p•Pi.single p (1:ℂ) by rw [←pi_eq_sum_univ']]
  simp only [map_sum,map_smul,actualPortGrassGen432]

def actualPortAuxDrop432(p:n):Op n:=diagonal fun q=>if q=p then 0 else 1
def actualPortAuxDropAlg432(p:n):actualPortGrass432 n→ₐ[ℂ]actualPortGrass432 n:=
  ExteriorAlgebra.map (actualPortAuxDrop432 p).toLin'

theorem actualPortAuxDropGen432(p q:n):
    actualPortAuxDropAlg432 p (actualPortGrassGen432 q)=if q=p then 0 else actualPortGrassGen432 q:=by
  unfold actualPortAuxDropAlg432
  rw [actualPortGrassMapGen432]
  simp [actualPortAuxDrop432,diagonal_apply]

theorem actualPortAuxDropSpec432(p:n)(x:actualPortGrass432 n):
    actualPortAuxDropAlg432 p x=x-actualPortAuxDeriv432 p x*actualPortGrassGen432 p:=by
  induction x using CliffordAlgebra.right_induction (Q:=(0:QuadraticForm ℂ (n→ℂ))) with
  | algebraMap r=>
    have h:actualPortAuxDeriv432 p (algebraMap ℂ (actualPortGrass432 n) r)=0:=by
      rw [Algebra.algebraMap_eq_smul_one,map_smul,actualPortAuxDerivOne432,smul_zero]
    rw [h,zero_mul,sub_zero,AlgHom.commutes]
  | add x y hx hy=> rw [map_add,map_add,hx,hy,add_mul];abel
  | mul_ι v x hx=>
    change actualPortAuxDropAlg432 p (x*ExteriorAlgebra.ι ℂ v)=
      x*ExteriorAlgebra.ι ℂ v-actualPortAuxDeriv432 p (x*ExteriorAlgebra.ι ℂ v)*actualPortGrassGen432 p
    rw [actualPortAuxVectorGen432,Finset.mul_sum,map_sum,map_sum,Finset.sum_mul,←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro q hq
    rw [mul_smul_comm,map_smul,map_smul,map_mul,hx,actualPortAuxDropGen432,actualPortAuxDerivGen432,
      smul_mul_assoc,←smul_sub]
    congr 1
    by_cases h:q=p
    · subst q
      simp only [if_true]
      rw [mul_zero,sub_mul,mul_assoc,actualPortAuxGenSq432]
      simp
    · rw [if_neg h,if_neg (Ne.symm h),zero_sub,neg_mul,sub_neg_eq_add,sub_mul,mul_assoc,mul_assoc,
        actualPortAuxGenSwap432 p q,mul_neg,sub_neg_eq_add]

theorem actualPortAuxBerezinDeriv432(p:n)(x:actualPortGrass432 n):
    actualPortBerezinLight432 (actualPortAuxDeriv432 p x)=0:=by
  have h:=actualPortAuxDropSpec432 p (actualPortAuxDeriv432 p x)
  have z:actualPortAuxDeriv432 p (actualPortAuxDeriv432 p x)=0:=
    contractRight_contractRight (Q:=(0:QuadraticForm ℂ (n→ℂ))) (LinearMap.proj p) x
  rw [z,zero_mul,sub_zero] at h
  have d:det (actualPortAuxDrop432 p)=0:=by
    unfold actualPortAuxDrop432
    rw [det_diagonal]
    exact Finset.prod_eq_zero (Finset.mem_univ p) (by simp)
  have he:=actualPortBerezinMapApply432 (actualPortAuxDrop432 p).toLin' (actualPortAuxDeriv432 p x)
  change actualPortBerezinLight432 (actualPortAuxDropAlg432 p (actualPortAuxDeriv432 p x))=_ at he
  rw [h,LinearMap.det_toLin',d,zero_mul] at he
  exact he
end
end Paper
#print axioms Paper.actualPortAuxWordKill432
#print axioms Paper.actualPortAuxWordRepeat432
#print axioms Paper.actualPortAuxFormPowerZero432
#print axioms Paper.actualPortAuxBerezinDeriv432
