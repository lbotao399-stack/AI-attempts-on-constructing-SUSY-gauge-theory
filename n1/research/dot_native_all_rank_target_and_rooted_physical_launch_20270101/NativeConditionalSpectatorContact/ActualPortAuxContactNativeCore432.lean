import ActualPortGrassmannOrientation432
import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction

/-! Literal actual native exterior basis and Berezin orientation, with
the exact copied Paper.Duality right-contraction/word proofs. Local
spectator algebra accepts the precise original Gaussian-parts equation;
the actual Paper.Bilinear source is the later binding, not an extra
independence or physical measure assumption. -/
namespace Paper
open YM YM.CF YM.CF.Fock Matrix Complex Module CliffordAlgebra
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 2048
section
variable {n:Type*}[Fintype n][LinearOrder n]
lemma actualPortAuxGenSwap432 (p q : n) : (actualPortGrassGen432 p : actualPortGrass432 n)*actualPortGrassGen432 q=-(actualPortGrassGen432 q*actualPortGrassGen432 p) := eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap _ _)
lemma actualPortAuxGenSq432 (p : n) : (actualPortGrassGen432 p : actualPortGrass432 n)*actualPortGrassGen432 p=0 := ExteriorAlgebra.ι_sq_zero _
/-- The derivative from the right with respect to `θ_p`. -/
def actualPortAuxDeriv432 (p : n) : actualPortGrass432 n →ₗ[ℂ] actualPortGrass432 n := (contractRight (Q:=(0:QuadraticForm ℂ (n → ℂ)))).flip (LinearMap.proj p)
lemma actualPortAuxDerivOne432 (p : n) : actualPortAuxDeriv432 p (1 : actualPortGrass432 n)=0 := contractRight_one ..
lemma actualPortAuxDerivGen432 (p q : n) (x : actualPortGrass432 n) : actualPortAuxDeriv432 p (x*actualPortGrassGen432 q)=(if p=q then x else 0)-actualPortAuxDeriv432 p x*actualPortGrassGen432 q := by
  have h := contractRight_mul_ι (Q:=(0:QuadraticForm ℂ (n → ℂ))) (LinearMap.proj p) (Pi.single q 1) x
  refine h.trans ?_
  change (Pi.single q (1:ℂ) : n → ℂ) p • x-_=_
  by_cases k : p=q
  · subst k; simp only [Pi.single_eq_same,one_smul,if_true]; rfl
  · simp only [Pi.single_eq_of_ne k,zero_smul,if_neg k]; rfl
/-- The ordered product of generators. -/
def actualPortAuxWord432 (l : List n) : actualPortGrass432 n := (l.map actualPortGrassGen432).prod
lemma actualPortAuxWordAppend432 (l k : List n) : actualPortAuxWord432 (l++k)=actualPortAuxWord432 l*actualPortAuxWord432 k := by simp [actualPortAuxWord432]
lemma actualPortAuxWordSingle432 (p : n) : actualPortAuxWord432 [p]=(actualPortGrassGen432 p : actualPortGrass432 n) := by simp [actualPortAuxWord432]
lemma actualPortAuxWordSwap432 (p : n) (l : List n) : actualPortAuxWord432 l*actualPortGrassGen432 p=(-1:ℂ)^l.length • (actualPortGrassGen432 p*actualPortAuxWord432 l) := by
  induction l with
  | nil => simp [actualPortAuxWord432]
  | cons q l ih =>
    have e : actualPortAuxWord432 (q::l)=actualPortGrassGen432 q*actualPortAuxWord432 l := by simp [actualPortAuxWord432]
    rw [e,mul_assoc,ih,mul_smul_comm,← mul_assoc,actualPortAuxGenSwap432 q p,List.length_cons,pow_succ,mul_neg_one,neg_smul,neg_mul,smul_neg,mul_assoc]

lemma actualPortAuxDerivWord432 {p : n} {l : List n} (h : p ∉ l) (y : actualPortGrass432 n) : actualPortAuxDeriv432 p (y*actualPortAuxWord432 l)=(-1:ℂ)^l.length • (actualPortAuxDeriv432 p y*actualPortAuxWord432 l) := by
  induction l using List.reverseRecOn with
  | nil => simp [actualPortAuxWord432]
  | append_singleton l q ih =>
    rw [List.mem_append,not_or,List.mem_singleton] at h
    rw [actualPortAuxWordAppend432,actualPortAuxWordSingle432,← mul_assoc,actualPortAuxDerivGen432,if_neg h.2,ih h.1,List.length_append,List.length_singleton,pow_succ,mul_neg_one,neg_smul,
      smul_mul_assoc,zero_sub,mul_assoc]

theorem actualPortDerivAbsentWordNativeCore432 {p:n}{l:List n}(h:p∉l):
    actualPortAuxDeriv432 p (actualPortAuxWord432 l)=0 := by
  have hd:=actualPortAuxDerivWord432 (p:=p) (l:=l) h (1:actualPortGrass432 n)
  simpa [actualPortAuxDerivOne432] using hd


end
section
variable {n:Type*}[Fintype n][LinearOrder n][LinearOrder (n⊕n)]
def actualPortAuxEvalNativeCore432 (C B:Matrix n n ℂ)(Y:actualPortGrass432 (n⊕n)):ℂ :=
  actualPortBerezinLight432 (actualPortGrassGaussian432 (fromBlocks (-C) 0 0 B)*Y)


/-- Exact original Paper.Bilinear.gaussian_parts proposition, before
binding the imported proof. -/
def actualPortAuxIBPNativeCore432 (C B:Matrix n n ℂ):Prop :=
  ∀ (Y:actualPortGrass432 (n⊕n))(q:n),
    actualPortBerezinLight432 (actualPortGrassGaussian432 (fromBlocks (-C) 0 0 B)*(Y*actualPortGrassGen432 (Sum.inl q)))=
      ∑ r,C q r*actualPortBerezinLight432 (actualPortGrassGaussian432 (fromBlocks (-C) 0 0 B)*actualPortAuxDeriv432 (Sum.inl r) Y)

theorem actualPortAuxSingleZeroNativeCore432 (C B:Matrix n n ℂ)(a:Cᵀ= -C)(s:C*C= -1)(hparts:actualPortAuxIBPNativeCore432 C B)
    (q:n)(l:List (n⊕n))(h:∀ r,C q r≠0→Sum.inl r∉l):
    actualPortAuxEvalNativeCore432 C B (actualPortAuxWord432 l*actualPortGrassGen432 (Sum.inl q))=0 := by
  unfold actualPortAuxEvalNativeCore432
  rw [hparts (actualPortAuxWord432 l) q]
  apply Finset.sum_eq_zero
  intro r hr
  by_cases hz:C q r=0
  · simp [hz]
  · rw [actualPortDerivAbsentWordNativeCore432 (h r hz)]
    simp

theorem actualPortAuxPairContactNativeCore432 (C B:Matrix n n ℂ)(a:Cᵀ= -C)(s:C*C= -1)(hparts:actualPortAuxIBPNativeCore432 C B)
    (p q:n)(l:List (n⊕n))(h:∀ r,C q r≠0→Sum.inl r∉l):
    actualPortAuxEvalNativeCore432 C B ((actualPortAuxWord432 l*actualPortGrassGen432 (Sum.inl p))*actualPortGrassGen432 (Sum.inl q))=
      C q p*actualPortAuxEvalNativeCore432 C B (actualPortAuxWord432 l) := by
  unfold actualPortAuxEvalNativeCore432
  rw [hparts (actualPortAuxWord432 l*actualPortGrassGen432 (Sum.inl p)) q]
  rw [Finset.sum_eq_single p]
  · by_cases hz:C q p=0
    · simp [hz]
    · rw [actualPortAuxDerivGen432,actualPortDerivAbsentWordNativeCore432 (h p hz)]
      simp
  · intro r hr hne
    by_cases hz:C q r=0
    · simp [hz]
    · rw [actualPortAuxDerivGen432,actualPortDerivAbsentWordNativeCore432 (h r hz)]
      simp [hne]
  · simp

theorem actualPortAuxMixedContactZeroNativeCore432 (C B:Matrix n n ℂ)(a:Cᵀ= -C)(s:C*C= -1)(hparts:actualPortAuxIBPNativeCore432 C B)
    (p q:n)(l:List (n⊕n))(h:∀ r,C q r≠0→Sum.inl r∉l):
    actualPortAuxEvalNativeCore432 C B ((actualPortAuxWord432 l*actualPortGrassGen432 (Sum.inr p))*actualPortGrassGen432 (Sum.inl q))=0 := by
  unfold actualPortAuxEvalNativeCore432
  rw [hparts (actualPortAuxWord432 l*actualPortGrassGen432 (Sum.inr p)) q]
  apply Finset.sum_eq_zero
  intro r hr
  by_cases hz:C q r=0
  · simp [hz]
  · rw [actualPortAuxDerivGen432,actualPortDerivAbsentWordNativeCore432 (h r hz)]
    simp
theorem actualPortWordEvenPairCommuteNativeCore432 {k:Type*}[Fintype k][LinearOrder k]
    (l:List k)(p q:k):
    actualPortAuxWord432 l*(actualPortGrassGen432 p*actualPortGrassGen432 q)= (actualPortGrassGen432 p*actualPortGrassGen432 q)*actualPortAuxWord432 l := by
  have he:(-1:ℂ)^l.length*(-1:ℂ)^l.length=1:=by
    rw [←pow_two,←pow_mul,Nat.mul_comm,pow_mul]
    norm_num
  calc
    actualPortAuxWord432 l*(actualPortGrassGen432 p*actualPortGrassGen432 q)=(actualPortAuxWord432 l*actualPortGrassGen432 p)*actualPortGrassGen432 q := (mul_assoc _ _ _).symm
    _=((-1:ℂ)^l.length • (actualPortGrassGen432 p*actualPortAuxWord432 l))*actualPortGrassGen432 q := by rw [actualPortAuxWordSwap432 p l]
    _=(-1:ℂ)^l.length • (actualPortGrassGen432 p*(actualPortAuxWord432 l*actualPortGrassGen432 q)) := by rw [smul_mul_assoc,mul_assoc]
    _=(-1:ℂ)^l.length • (actualPortGrassGen432 p*((-1:ℂ)^l.length • (actualPortGrassGen432 q*actualPortAuxWord432 l))) := by rw [actualPortAuxWordSwap432 q l]
    _=(actualPortGrassGen432 p*actualPortGrassGen432 q)*actualPortAuxWord432 l := by rw [mul_smul_comm,smul_smul,he,one_smul,←mul_assoc]

theorem actualPortAuxPairInsideNativeCore432 (C B:Matrix n n ℂ)(a:Cᵀ= -C)(s:C*C= -1)(hparts:actualPortAuxIBPNativeCore432 C B)
    (p q:n)(l r:List (n⊕n))
    (h:∀ k,C q k≠0→Sum.inl k∉l++r):
    actualPortAuxEvalNativeCore432 C B (actualPortAuxWord432 l*(actualPortGrassGen432 (Sum.inl p)*actualPortGrassGen432 (Sum.inl q))*actualPortAuxWord432 r)=
      C q p*actualPortAuxEvalNativeCore432 C B (actualPortAuxWord432 (l++r)) := by
  rw [mul_assoc,←actualPortWordEvenPairCommuteNativeCore432 r,←mul_assoc,←actualPortAuxWordAppend432,←mul_assoc]
  exact actualPortAuxPairContactNativeCore432 C B a s hparts p q (l++r) h

theorem actualPortAuxMixedInsideNativeCore432 (C B:Matrix n n ℂ)(a:Cᵀ= -C)(s:C*C= -1)(hparts:actualPortAuxIBPNativeCore432 C B)
    (p q:n)(l r:List (n⊕n))
    (h:∀ k,C q k≠0→Sum.inl k∉l++r):
    actualPortAuxEvalNativeCore432 C B (actualPortAuxWord432 l*(actualPortGrassGen432 (Sum.inr p)*actualPortGrassGen432 (Sum.inl q))*actualPortAuxWord432 r)=0 := by
  rw [mul_assoc,←actualPortWordEvenPairCommuteNativeCore432 r,←mul_assoc,←actualPortAuxWordAppend432,←mul_assoc]
  exact actualPortAuxMixedContactZeroNativeCore432 C B a s hparts p q (l++r) h

theorem actualPortAuxSingleInsideNativeCore432 (C B:Matrix n n ℂ)(a:Cᵀ= -C)(s:C*C= -1)(hparts:actualPortAuxIBPNativeCore432 C B)
    (q:n)(l r:List (n⊕n))
    (h:∀ k,C q k≠0→Sum.inl k∉l++r):
    actualPortAuxEvalNativeCore432 C B (actualPortAuxWord432 l*actualPortGrassGen432 (Sum.inl q)*actualPortAuxWord432 r)=0 := by
  have hswap:actualPortGrassGen432 (Sum.inl q)*actualPortAuxWord432 r=
    (-1:ℂ)^r.length • (actualPortAuxWord432 r*actualPortGrassGen432 (Sum.inl q)):=by
    rw [actualPortAuxWordSwap432,smul_smul]
    have he:(-1:ℂ)^r.length*(-1:ℂ)^r.length=1:=by
      rw [←pow_two,←pow_mul,Nat.mul_comm,pow_mul]
      norm_num
    rw [he,one_smul]
  have heval : ∀ (c:ℂ)(Y:actualPortGrass432 (n⊕n)), actualPortAuxEvalNativeCore432 C B (c • Y)=
      c • actualPortAuxEvalNativeCore432 C B Y := by
    intro c Y
    simp only [actualPortAuxEvalNativeCore432,mul_smul_comm,map_smul]
  rw [mul_assoc,hswap,mul_smul_comm,←mul_assoc,←actualPortAuxWordAppend432,heval,
    actualPortAuxSingleZeroNativeCore432 C B a s hparts q (l++r) h,smul_zero]

/-- The shear replaces each original component by ξ+λ. -/
def actualPortAuxSigmaNativeCore432 (q:n):actualPortGrass432 (n⊕n) := actualPortGrassGen432 (Sum.inl q)+actualPortGrassGen432 (Sum.inr q)

theorem actualPortAuxEvalAddNativeCore432 (C B:Matrix n n ℂ)(Y Z:actualPortGrass432 (n⊕n)):
    actualPortAuxEvalNativeCore432 C B (Y+Z)=actualPortAuxEvalNativeCore432 C B Y+actualPortAuxEvalNativeCore432 C B Z := by
  simp only [actualPortAuxEvalNativeCore432,mul_add,map_add]

theorem actualPortAuxEvalSmulNativeCore432 (C B:Matrix n n ℂ)(c:ℂ)(Y:actualPortGrass432 (n⊕n)):
    actualPortAuxEvalNativeCore432 C B (c • Y)=c*actualPortAuxEvalNativeCore432 C B Y := by
  simp only [actualPortAuxEvalNativeCore432,mul_smul_comm,map_smul,smul_eq_mul]

theorem actualPortAuxEvalSumNativeCore432 {ι:Type*}(C B:Matrix n n ℂ)(s:Finset ι)(Y:ι→actualPortGrass432 (n⊕n)):
    actualPortAuxEvalNativeCore432 C B (∑ i∈s,Y i)=∑ i∈s,actualPortAuxEvalNativeCore432 C B (Y i) := by
  simp only [actualPortAuxEvalNativeCore432,Finset.mul_sum,map_sum]

theorem actualPortAuxEvalSubNativeCore432 (C B:Matrix n n ℂ)(Y Z:actualPortGrass432 (n⊕n)):
    actualPortAuxEvalNativeCore432 C B (Y-Z)=actualPortAuxEvalNativeCore432 C B Y-actualPortAuxEvalNativeCore432 C B Z := by
  simp only [actualPortAuxEvalNativeCore432,mul_sub,map_sub]

theorem actualPortAuxSigmaInsideNativeCore432 (C B:Matrix n n ℂ)(a:Cᵀ= -C)(s:C*C= -1)(hparts:actualPortAuxIBPNativeCore432 C B)
    (q:n)(l r:List (n⊕n))(h:∀ k,C q k≠0→Sum.inl k∉l++r):
    actualPortAuxEvalNativeCore432 C B (actualPortAuxWord432 l*actualPortAuxSigmaNativeCore432 q*actualPortAuxWord432 r)=
      actualPortAuxEvalNativeCore432 C B (actualPortAuxWord432 l*actualPortGrassGen432 (Sum.inr q)*actualPortAuxWord432 r) := by
  simp only [actualPortAuxSigmaNativeCore432,mul_add,add_mul,actualPortAuxEvalAddNativeCore432,
    actualPortAuxSingleInsideNativeCore432 C B a s hparts q l r h,zero_add]

/-- Exact single local σ-pair correction with arbitrary separated spectator words. -/
theorem actualPortAuxSigmaPairInsideNativeCore432 (C B:Matrix n n ℂ)(a:Cᵀ= -C)(s:C*C= -1)(hparts:actualPortAuxIBPNativeCore432 C B)
    (p q:n)(l r:List (n⊕n))
    (hp:∀ k,C p k≠0→Sum.inl k∉l++r)
    (hq:∀ k,C q k≠0→Sum.inl k∉l++r):
    actualPortAuxEvalNativeCore432 C B (actualPortAuxWord432 l*(actualPortAuxSigmaNativeCore432 p*actualPortAuxSigmaNativeCore432 q)*actualPortAuxWord432 r)=
      actualPortAuxEvalNativeCore432 C B (actualPortAuxWord432 l*(actualPortGrassGen432 (Sum.inr p)*actualPortGrassGen432 (Sum.inr q))*actualPortAuxWord432 r)+
      C q p*actualPortAuxEvalNativeCore432 C B (actualPortAuxWord432 (l++r)) := by
  have hm:actualPortAuxEvalNativeCore432 C B (actualPortAuxWord432 l*(actualPortGrassGen432 (Sum.inl p)*actualPortGrassGen432 (Sum.inr q))*actualPortAuxWord432 r)=0 := by
    rw [actualPortAuxGenSwap432,mul_neg,neg_mul]
    have hg:∀ Y:actualPortGrass432 (n⊕n),actualPortAuxEvalNativeCore432 C B (-Y)= -actualPortAuxEvalNativeCore432 C B Y := by
      intro Y; simp [actualPortAuxEvalNativeCore432,mul_neg]
    rw [hg,actualPortAuxMixedInsideNativeCore432 C B a s hparts q p l r hp,neg_zero]
  simp only [actualPortAuxSigmaNativeCore432,add_mul,mul_add,actualPortAuxEvalAddNativeCore432,
    actualPortAuxPairInsideNativeCore432 C B a s hparts p q l r hq,hm,
    actualPortAuxMixedInsideNativeCore432 C B a s hparts p q l r hq,add_zero,zero_add,add_comm]


end
end
end Paper
#print axioms Paper.actualPortAuxSingleZeroNativeCore432
#print axioms Paper.actualPortAuxPairContactNativeCore432
#print axioms Paper.actualPortAuxSigmaPairInsideNativeCore432
