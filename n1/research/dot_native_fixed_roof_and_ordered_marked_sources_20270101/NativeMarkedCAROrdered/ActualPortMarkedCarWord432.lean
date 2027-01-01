import ActualPortMarkedCarFourier432
/-! Exact ordered-word Fourier substitution in the doubled native CAR.
Raw upper lambda creation stays; raw lower sigma creation becomes the
fixed -J linear combination of lower lambda annihilations. The two
prefix anticommutation signs cancel. No conditioning on nonzero state. -/
namespace Paper
open YM YM.CF YM.CF.Fock Matrix Finset
open scoped BigOperators
noncomputable section
variable {n:Type*}[Fintype n][LinearOrder n][LinearOrder (n⊕n)]
set_option maxHeartbeats 800000

def actualPortMarkedRawOp432(s:Finset n)(i:n):FC (n⊕n):=
  if i∈s then put (Sum.inl i : n⊕n) else put (Sum.inr i : n⊕n)

def actualPortMarkedFourierOp432(s:Finset n)(J:Op n)(i:n):FC (n⊕n):=
  if i∈s then -(∑r,J i r • takeF (Sum.inr r : n⊕n)) else put (Sum.inr i : n⊕n)

def actualPortMarkedRawWord432(s:Finset n)(l:List n):FC (n⊕n):=(l.map (actualPortMarkedRawOp432 s)).prod

def actualPortMarkedFourierWord432(s:Finset n)(J:Op n)(l:List n):FC (n⊕n):=(l.map (actualPortMarkedFourierOp432 s J)).prod

def actualPortCarTopLM432(M:Op (n⊕n)):Wave (n⊕n)→ₗ[ℂ]ℂ where
  toFun:=actualPortPairPolyTop432 M
  map_add' x y:=by unfold actualPortPairPolyTop432;rw [map_add];rfl
  map_smul' c x:=by unfold actualPortPairPolyTop432;rw [map_smul];rfl

theorem actualPortMarkedRawPutSwap432(s:Finset n)(l:List n)(q:n):
    actualPortMarkedRawWord432 s l*put (Sum.inl q : n⊕n)=(-1:ℂ)^l.length •
      (put (Sum.inl q : n⊕n)*actualPortMarkedRawWord432 s l):=by
  induction l with
  | nil => simp [actualPortMarkedRawWord432]
  | cons i l ih =>
    have hs:actualPortMarkedRawOp432 s i*put (Sum.inl q : n⊕n)=
      -(put (Sum.inl q : n⊕n)*actualPortMarkedRawOp432 s i):=by
      unfold actualPortMarkedRawOp432
      split_ifs <;> exact eq_neg_of_add_eq_zero_left (put_put ..)
    simp only [actualPortMarkedRawWord432,List.map_cons,List.prod_cons,List.length_cons] at ih ⊢
    -- keep the raw-word tail explicit to use induction equality
    rw [mul_assoc,ih,mul_smul_comm,←mul_assoc,hs,neg_mul,pow_succ,mul_neg_one,neg_smul,smul_neg,mul_assoc]

theorem actualPortTakeRawSwap432(s:Finset n)(l:List n)(r:n)(hr:r∈s):
    takeF (Sum.inr r : n⊕n)*actualPortMarkedRawWord432 s l=(-1:ℂ)^l.length •
      (actualPortMarkedRawWord432 s l*takeF (Sum.inr r : n⊕n)):=by
  induction l with
  | nil => simp [actualPortMarkedRawWord432]
  | cons i l ih =>
    have hs:takeF (Sum.inr r : n⊕n)*actualPortMarkedRawOp432 s i=
      -(actualPortMarkedRawOp432 s i*takeF (Sum.inr r : n⊕n)):=by
      unfold actualPortMarkedRawOp432
      split_ifs with hi
      · exact eq_neg_of_add_eq_zero_left (by simpa using (mixed (Sum.inr r:n⊕n) (Sum.inl i:n⊕n)))
      · have hn:r≠i:=fun h=>hi (h▸hr)
        exact eq_neg_of_add_eq_zero_left (by simpa [hn] using (mixed (Sum.inr r:n⊕n) (Sum.inr i:n⊕n)))
    simp only [actualPortMarkedRawWord432,List.map_cons,List.prod_cons,List.length_cons] at ih ⊢
    rw [←mul_assoc,hs,neg_mul,mul_assoc,ih,mul_smul_comm,pow_succ,mul_neg_one,neg_smul]
    simp only [mul_assoc]

theorem actualPortMarkedFourierLast432(s:Finset n)(J:Op n)(hJ:Jᵀ= -J)(hSq:J*J= -cutM s)
    (hSupport:∀i r,r∉s→J i r=0)(l:List n)(q:n)(w:Wave (n⊕n)):
    let K:=actualPortCarFourierKernel432 J
    let A:=actualPortMarkedRawWord432 s l
    actualPortPairPolyTop432 K (acts (A*actualPortMarkedRawOp432 s q) w)=
      actualPortPairPolyTop432 K (acts (A*actualPortMarkedFourierOp432 s J q) w):=by
  intro K A
  let T:=actualPortCarTopLM432 K
  by_cases hq:q∈s
  · rw [show actualPortMarkedRawOp432 s q=put (Sum.inl q:n⊕n) from if_pos hq,
      show actualPortMarkedFourierOp432 s J q= -(∑r,J q r•takeF (Sum.inr r:n⊕n)) from if_pos hq]
    change T (acts (A*put (Sum.inl q:n⊕n)) w)=T (acts (A* -(∑r,J q r•takeF (Sum.inr r:n⊕n))) w)
    rw [actualPortMarkedRawPutSwap432 s l q,act_smul,act_mul,map_smul]
    change (-1:ℂ)^l.length*actualPortPairPolyTop432 K (acts (put (Sum.inl q:n⊕n)) (acts A w))=_
    rw [actualPortCarFourierTransfer432 J s hJ hSq q hq,mul_neg,Finset.mul_sum]
    rw [mul_neg,act_neg,map_neg,mul_sum,act_sum,map_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro r hr
    rw [Matrix.mul_smul,act_smul,map_smul,smul_eq_mul]
    by_cases hrs:r∈s
    · rw [←act_mul,actualPortTakeRawSwap432 s l r hrs,act_smul]
      change (-1:ℂ)^l.length*(J q r*T ((-1:ℂ)^l.length • acts (A*takeF (Sum.inr r:n⊕n)) w))=_
      rw [map_smul,smul_eq_mul]
      have hsq:(-1:ℂ)^l.length*(-1:ℂ)^l.length=1:=by rw [←mul_pow];norm_num
      calc
        _=J q r*((-1:ℂ)^l.length*(-1:ℂ)^l.length)*T (acts (A*takeF (Sum.inr r:n⊕n)) w):=by ring
        _=_:=by rw [hsq,mul_one]
    · simp [hSupport q r hrs]
  · rw [show actualPortMarkedRawOp432 s q=put (Sum.inr q:n⊕n) from if_neg hq,
      show actualPortMarkedFourierOp432 s J q=put (Sum.inr q:n⊕n) from if_neg hq]

theorem actualPortMarkedCarWord432(s:Finset n)(J:Op n)(hJ:Jᵀ= -J)(hSq:J*J= -cutM s)
    (hSupport:∀i r,r∉s→J i r=0)(l:List n)(w:Wave (n⊕n)):
    actualPortPairPolyTop432 (actualPortCarFourierKernel432 J) (acts (actualPortMarkedRawWord432 s l) w)=
    actualPortPairPolyTop432 (actualPortCarFourierKernel432 J) (acts (actualPortMarkedFourierWord432 s J l) w):=by
  induction l using List.reverseRecOn generalizing w with
  | nil => simp [actualPortMarkedRawWord432,actualPortMarkedFourierWord432]
  | append_singleton l q ih =>
    rw [show actualPortMarkedRawWord432 s (l++[q])=actualPortMarkedRawWord432 s l*actualPortMarkedRawOp432 s q by simp [actualPortMarkedRawWord432,List.map_append,List.prod_append],
      actualPortMarkedFourierLast432 s J hJ hSq hSupport l q w,act_mul,ih,
      show actualPortMarkedFourierWord432 s J (l++[q])=actualPortMarkedFourierWord432 s J l*actualPortMarkedFourierOp432 s J q by simp [actualPortMarkedFourierWord432,List.map_append,List.prod_append],act_mul]
end
end Paper
#print axioms Paper.actualPortMarkedRawPutSwap432
#print axioms Paper.actualPortTakeRawSwap432
#print axioms Paper.actualPortMarkedCarWord432
