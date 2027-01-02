import Step05ActualNativeFineChannelTensorPolynomial432

/-! Complete literal original quartic fine action with same
actual F/E rows and the Wilson once-per-face color contraction. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCanonicalLiftPath851
open scoped BigOperators Matrix.Norms.L2Operator
variable (N:ℕ+)
local instance :NeZero N.val:=⟨N.ne_zero⟩
local notation "V"=>RawTopPhysicalPotential432 N.val
local notation "S"=>RawTopNativePhysicalJetSlot432 N.val
local notation "R"=>Site N.val

theorem rawTopNativeActualFineWilsonQuarticPolynomial432(A:V)(x:R)(p:HistTwo):
    (∑c:Fin 3,(rawTopOrdinaryPhysicalFineTaylorF432 N A (x,p,c) 1)^2)^2=
      ∑q:Fin 4→S,rawTopNativeFineP4WilsonQuarticTensor432 p x q*∏t:Fin 4,A (q t).1 (q t).2:=by
  classical
  let v:=fun q:S=>A q.1 q.2
  let F:=fun c=>rawTopOrdinaryPhysicalFineTaylorF432 N A (x,p,c) 1
  let T:=fun c:Fin 3=>rawTopNativeTensorConcat432 (rawTopNativeFineFRowTensor432 (n:=N.val) 1 p c) (rawTopNativeFineFRowTensor432 (n:=N.val) 1 p c)
  have hF(c:Fin 3):F c=∑q:Fin 1→S,rawTopNativeFineFRowTensor432 1 p c x q*∏t:Fin 1,v (q t):=
    rawTopNativeActualFineFAllBasisPolynomial432 N A x p c 1 (by decide)
  have hT(c:Fin 3):(F c)^2=∑q:Fin 2→S,T c x q*∏t:Fin 2,v (q t):=by
    unfold T
    rw [rawTopNativeTensorConcatPolynomial432 (rawTopNativeFineFRowTensor432 (n:=N.val) 1 p c) (rawTopNativeFineFRowTensor432 (n:=N.val) 1 p c) v x,←hF,pow_two]
  have hPair(c d:Fin 3):((F c)^2)*((F d)^2)=
      ∑q:Fin 4→S,rawTopNativeTensorConcat432 (T c) (T d) x q*∏t:Fin 4,v (q t):=by
    rw [rawTopNativeTensorConcatPolynomial432 (T c) (T d) v x,←hT,←hT]
  unfold rawTopNativeFineP4WilsonQuarticTensor432
  change (∑c:Fin 3,(F c)^2)^2=_
  rw [pow_two,Finset.sum_mul]
  simp_rw [Finset.mul_sum,hPair,Finset.sum_mul]
  let G:=fun (c d:Fin 3)(q:Fin 4→S)=>rawTopNativeTensorConcat432 (T c) (T d) x q*∏t:Fin 4,v (q t)
  change (∑c:Fin 3,∑d:Fin 3,∑q:Fin 4→S,G c d q)=∑q:Fin 4→S,∑c:Fin 3,∑d:Fin 3,G c d q
  calc
    _=∑c:Fin 3,∑q:Fin 4→S,∑d:Fin 3,G c d q:=Finset.sum_congr rfl (fun _ _=>Finset.sum_comm)
    _=_:=Finset.sum_comm

theorem rawTopNativeActualFineP4ChannelPolynomial432(J:ℕ)(steps:List ActualOrdinaryHistoryStep)
    (hA:ActualHistUniformAdmission432 J steps)(hJ:1≤J)(κmin:ℝ)(hmin:0<κmin)(hκ:∀s∈steps,κmin≤s.κ)
    (row:ActualOrdinaryRowConstants)(hRow:ActualOldHistUniformRowChoice432 J κmin row)(A:V):
    rawTopOrdinaryFineP4Channel432 N steps row A=
      rawTopNativeTensorPolynomial432 (rawTopNativeFineP4RootTensor432 steps row) (fun q:S=>A q.1 q.2):=by
  classical
  let v:=fun q:S=>A q.1 q.2
  let F:=fun k p c x=>rawTopOrdinaryPhysicalFineTaylorF432 N A (x,p,c) k
  let E:=fun k p c x=>rawTopOrdinaryPhysicalFineTaylorE432 N steps row A (x,p,c) k
  let T:=fun (p:HistTwo)(c:Fin 3)(x:R)(q:Fin 4→S)=>
    row.cdfine*(rawTopNativeTensorConcat432 (rawTopNativeFineFRowTensor432 1 p c) (rawTopNativeFineFRowTensor432 3 p c) x q+
      (1/2:ℝ)*rawTopNativeTensorConcat432 (rawTopNativeFineFRowTensor432 2 p c) (rawTopNativeFineFRowTensor432 2 p c) x q)+
    rawTopNativeTensorConcat432 (rawTopNativeFineERowTensor432 1 steps row p c) (rawTopNativeFineERowTensor432 3 steps row p c) x q+
    (1/2:ℝ)*rawTopNativeTensorConcat432 (rawTopNativeFineERowTensor432 2 steps row p c) (rawTopNativeFineERowTensor432 2 steps row p c) x q
  have hF(k:ℕ)(hk:k≤4)(x:R)(p:HistTwo)(c:Fin 3):F k p c x=
      ∑q:Fin k→S,rawTopNativeFineFRowTensor432 k p c x q*∏t:Fin k,v (q t):=
    rawTopNativeActualFineFAllBasisPolynomial432 N A x p c k hk
  have hE(k:ℕ)(hk:k≤4)(x:R)(p:HistTwo)(c:Fin 3):E k p c x=
      ∑q:Fin k→S,rawTopNativeFineERowTensor432 k steps row p c x q*∏t:Fin k,v (q t):=
    rawTopNativeActualFineEAllBasisPolynomial432 N J steps hA hJ κmin hmin hκ row hRow A x p c k hk
  have hP(x:R)(p:HistTwo)(c:Fin 3):
      row.cdfine*(F 1 p c x*F 3 p c x+(1/2:ℝ)*(F 2 p c x)^2)+
        E 1 p c x*E 3 p c x+(1/2:ℝ)*(E 2 p c x)^2=
      ∑q:Fin 4→S,T p c x q*∏t:Fin 4,v (q t):=by
    unfold T
    simp_rw [mul_add,add_mul,Finset.sum_add_distrib,mul_assoc,←Finset.mul_sum]
    have hf13:=rawTopNativeTensorConcatPolynomial432 (rawTopNativeFineFRowTensor432 1 p c)
      (rawTopNativeFineFRowTensor432 3 p c) v x
    have hf22:=rawTopNativeTensorConcatPolynomial432 (rawTopNativeFineFRowTensor432 2 p c)
      (rawTopNativeFineFRowTensor432 2 p c) v x
    have he13:=rawTopNativeTensorConcatPolynomial432 (rawTopNativeFineERowTensor432 1 steps row p c)
      (rawTopNativeFineERowTensor432 3 steps row p c) v x
    have he22:=rawTopNativeTensorConcatPolynomial432 (rawTopNativeFineERowTensor432 2 steps row p c)
      (rawTopNativeFineERowTensor432 2 steps row p c) v x
    rw [←hF 1 (by omega) x p c,←hF 3 (by omega) x p c] at hf13
    simp_rw [←hF 2 (by omega) x p c] at hf22
    rw [←hE 1 (by omega) x p c,←hE 3 (by omega) x p c] at he13
    simp_rw [←hE 2 (by omega) x p c] at he22
    rw [hf13,hf22,he13,he22]
    <;>ring
  unfold rawTopOrdinaryFineP4Channel432 rawTopNativeTensorPolynomial432 rawTopNativeFineP4RootTensor432
  rw [Fintype.sum_prod_type (α₁:=Site N.val) (α₂:=HistTwo×Fin 3), Fintype.sum_prod_type (α₁:=Site N.val) (α₂:=HistTwo)]
  simp only [Fintype.sum_prod_type (α₁:=HistTwo) (α₂:=Fin 3)]
  rw [Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  change (∑p:HistTwo,∑c:Fin 3,(row.cdfine*(F 1 p c x*F 3 p c x+(1/2:ℝ)*(F 2 p c x)^2)+
      E 1 p c x*E 3 p c x+(1/2:ℝ)*(E 2 p c x)^2))+
      (row.cdfine/8)*(∑p:HistTwo,(∑c:Fin 3,(F 1 p c x)^2)^2)=
    ∑q:Fin 4→S,((∑p:HistTwo,∑c:Fin 3,T p c x q)+(row.cdfine/8)*(∑p:HistTwo,rawTopNativeFineP4WilsonQuarticTensor432 p x q))*∏t:Fin 4,v (q t)
  simp_rw [hP]
  have hW(p:HistTwo):(∑c:Fin 3,(F 1 p c x)^2)^2=
      ∑q:Fin 4→S,rawTopNativeFineP4WilsonQuarticTensor432 p x q*∏t:Fin 4,v (q t):=
    rawTopNativeActualFineWilsonQuarticPolynomial432 N A x p
  simp_rw [hW]
  have hMain:(∑p:HistTwo,∑c:Fin 3,∑q:Fin 4→S,T p c x q*∏t:Fin 4,v (q t))=
      ∑q:Fin 4→S,∑p:HistTwo,∑c:Fin 3,T p c x q*∏t:Fin 4,v (q t):=by
    calc
      _=∑p:HistTwo,∑q:Fin 4→S,∑c:Fin 3,T p c x q*∏t:Fin 4,v (q t):=Finset.sum_congr rfl (fun _ _=>Finset.sum_comm)
      _=_:=Finset.sum_comm
  -- Literal once-per-face Wilson part has its own independent two-roster exchange.
  have hWilson:(∑p:HistTwo,∑q:Fin 4→S,rawTopNativeFineP4WilsonQuarticTensor432 p x q*∏t:Fin 4,v (q t))=
      ∑q:Fin 4→S,∑p:HistTwo,rawTopNativeFineP4WilsonQuarticTensor432 p x q*∏t:Fin 4,v (q t):=Finset.sum_comm
  -- Reassociation is scalar only; the original face/color factors remain.
  rw [hMain,hWilson]
  simp_rw [add_mul,Finset.sum_add_distrib,Finset.sum_mul,mul_assoc,Finset.mul_sum]
  simp_rw [Finset.sum_mul,Finset.mul_sum]
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeActualFineWilsonQuarticPolynomial432
#print axioms Step17Source.Occupied.Marked.rawTopNativeActualFineP4ChannelPolynomial432
