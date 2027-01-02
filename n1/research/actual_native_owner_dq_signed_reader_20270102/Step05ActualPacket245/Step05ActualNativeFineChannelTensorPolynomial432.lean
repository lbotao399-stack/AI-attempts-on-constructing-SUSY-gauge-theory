import Step05ActualNativeActualFineAllDegreePolynomial432
import Step05ActualNativeFineP3P4RootTensor432
import Step05ActualNativeNumberedTensorForce432

/-! Literal original fine P3 and P4 channels equal their complete
numbered local tensor polynomial. The Wilson quartic is outside the
color sum, and the E row uses the actual inherited weighted cover. -/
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

theorem rawTopNativeActualFineP3ChannelPolynomial432(J:ℕ)(steps:List ActualOrdinaryHistoryStep)
    (hA:ActualHistUniformAdmission432 J steps)(hJ:1≤J)(κmin:ℝ)(hmin:0<κmin)(hκ:∀s∈steps,κmin≤s.κ)
    (row:ActualOrdinaryRowConstants)(hRow:ActualOldHistUniformRowChoice432 J κmin row)(A:V):
    rawTopOrdinaryFineP3Channel432 N steps row A=
      rawTopNativeTensorPolynomial432 (rawTopNativeFineP3RootTensor432 steps row) (fun q:S=>A q.1 q.2):=by
  classical
  let v:=fun q:S=>A q.1 q.2
  let F:=fun k p c x=>rawTopOrdinaryPhysicalFineTaylorF432 N A (x,p,c) k
  let E:=fun k p c x=>rawTopOrdinaryPhysicalFineTaylorE432 N steps row A (x,p,c) k
  have hF(k:ℕ)(hk:k≤4)(x:R)(p:HistTwo)(c:Fin 3):F k p c x=
      ∑q:Fin k→S,rawTopNativeFineFRowTensor432 k p c x q*∏t:Fin k,v (q t):=
    rawTopNativeActualFineFAllBasisPolynomial432 N A x p c k hk
  have hE(k:ℕ)(hk:k≤4)(x:R)(p:HistTwo)(c:Fin 3):E k p c x=
      ∑q:Fin k→S,rawTopNativeFineERowTensor432 k steps row p c x q*∏t:Fin k,v (q t):=
    rawTopNativeActualFineEAllBasisPolynomial432 N J steps hA hJ κmin hmin hκ row hRow A x p c k hk
  have hP(x:R)(p:HistTwo)(c:Fin 3):
      row.cdfine*F 1 p c x*F 2 p c x+E 1 p c x*E 2 p c x=
      ∑q:Fin 3→S,(row.cdfine*rawTopNativeTensorConcat432 (rawTopNativeFineFRowTensor432 1 p c)
        (rawTopNativeFineFRowTensor432 2 p c) x q+
        rawTopNativeTensorConcat432 (rawTopNativeFineERowTensor432 1 steps row p c)
          (rawTopNativeFineERowTensor432 2 steps row p c) x q)*∏t:Fin 3,v (q t):=by
    simp_rw [add_mul,Finset.sum_add_distrib,mul_assoc,←Finset.mul_sum]
    have hf:=rawTopNativeTensorConcatPolynomial432 (rawTopNativeFineFRowTensor432 1 p c)
      (rawTopNativeFineFRowTensor432 2 p c) v x
    have he:=rawTopNativeTensorConcatPolynomial432 (rawTopNativeFineERowTensor432 1 steps row p c)
      (rawTopNativeFineERowTensor432 2 steps row p c) v x
    rw [←hF 1 (by omega) x p c,←hF 2 (by omega) x p c] at hf
    rw [←hE 1 (by omega) x p c,←hE 2 (by omega) x p c] at he
    rw [hf,he]
  unfold rawTopOrdinaryFineP3Channel432 rawTopNativeTensorPolynomial432 rawTopNativeFineP3RootTensor432
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro x _
  rw [Fintype.sum_prod_type]
  change (∑p:HistTwo,∑c:Fin 3,(row.cdfine*F 1 p c x*F 2 p c x+E 1 p c x*E 2 p c x))=_
  simp_rw [hP,Finset.sum_mul]
  let G:=fun (p:HistTwo)(c:Fin 3)(q:Fin 3→S)=>
    (row.cdfine*rawTopNativeTensorConcat432 (rawTopNativeFineFRowTensor432 1 p c)
      (rawTopNativeFineFRowTensor432 2 p c) x q+
      rawTopNativeTensorConcat432 (rawTopNativeFineERowTensor432 1 steps row p c)
        (rawTopNativeFineERowTensor432 2 steps row p c) x q)*∏t:Fin 3,v (q t)
  change (∑p:HistTwo,∑c:Fin 3,∑q:Fin 3→S,G p c q)=∑q:Fin 3→S,∑p:HistTwo,∑c:Fin 3,G p c q
  calc
    _=∑p:HistTwo,∑q:Fin 3→S,∑c:Fin 3,G p c q:=Finset.sum_congr rfl (fun p _=>Finset.sum_comm)
    _=_:=Finset.sum_comm

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeActualFineP3ChannelPolynomial432
