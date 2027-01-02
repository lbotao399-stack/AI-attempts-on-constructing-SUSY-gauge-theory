import Step05ActualNativePriorLeadingWordCore432
import Step05ActualNativePhysicalJetPolarPriceCore432
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCanonicalLiftPath851
open XuGap.ActualNativeSignedRootedPredictor851
open scoped BigOperators Topology
open Filter
section
variable (N:ℕ+)
local instance priorQuarticLocal : NeZero N.val:=⟨N.ne_zero⟩
local notation "S"=>RawTopNativePhysicalJetSlot432 N.val
local notation "Q"=>RawTopNativePhysicalJetSlot432 N.val
local notation "V"=>RawTopPhysicalPotential432 N.val
local notation "X"=>Site N.val
def rawTopNativePriorQuarticLeafDegree432(j i:Fin 3):ℕ:=if i=j then 2 else 1

def rawTopNativePriorQuarticLeafLabel432(j i:Fin 3)(q:Fin 4→S)
    (t:Fin (rawTopNativePriorQuarticLeafDegree432 j i)):S:=
  if t.val=0 then q (Fin.castAdd 1 i) else q 3

def rawTopNativePriorQuarticLeafTensor432(x:Site N.val)(z:Fin 2→LiftVector)
    (f:Fin 3→HistTwo)(c:Fin 3→Fin 3)(j i:Fin 3)
    (q:Fin (rawTopNativePriorQuarticLeafDegree432 j i)→S):ℝ:=
  rawTopNativePhysicalPolarized432
    (fun A:V=>rawTopDirectC3Leaf432 N A x z f c i (rawTopNativePriorQuarticLeafDegree432 j i))
    (fun t=>rawTopNativePhysicalJetBasis432 (q t))

def rawTopNativeC3PriorQuarticRootTensorTerm432(x:Site N.val)(z:Fin 2→LiftVector)
    (f:Fin 3→HistTwo)(c:Fin 3→Fin 3)(j:Fin 3)(q:Fin 4→S):ℝ:=
  ∏i:Fin 3,rawTopNativePriorQuarticLeafTensor432 N x z f c j i
    (rawTopNativePriorQuarticLeafLabel432 N j i q)

def rawTopNativeC3PriorQuarticRootTensor432(x:Site N.val)(z:Fin 2→LiftVector)
    (f:Fin 3→HistTwo)(c:Fin 3→Fin 3)(q:Fin 4→S):ℝ:=
  ∑j:Fin 3,rawTopNativeC3PriorQuarticRootTensorTerm432 N x z f c j q

def rawTopNativePriorQuarticFirst432(j i:Fin 3):Fin (rawTopNativePriorQuarticLeafDegree432 j i):=
  ⟨0,by unfold rawTopNativePriorQuarticLeafDegree432;split <;> omega⟩

def rawTopNativePriorQuarticSecond432(j:Fin 3):Fin (rawTopNativePriorQuarticLeafDegree432 j j):=
  ⟨1,by simp [rawTopNativePriorQuarticLeafDegree432]⟩

def rawTopNativePriorQuarticSlotEquiv432(j:Fin 3):
    (Fin 4→S)≃(∀i:Fin 3,Fin (rawTopNativePriorQuarticLeafDegree432 j i)→S) where
  toFun q:=fun i=>rawTopNativePriorQuarticLeafLabel432 N j i q
  invFun v:=fun t=>if h:t.val<3 then
    v ⟨t.val,h⟩ (rawTopNativePriorQuarticFirst432 j ⟨t.val,h⟩)
    else v j (rawTopNativePriorQuarticSecond432 j)
  left_inv q:=by
    funext t
    by_cases h:t.val<3
    · simp only [dif_pos h,rawTopNativePriorQuarticLeafLabel432,rawTopNativePriorQuarticFirst432,if_true]
      congr
    · have ht:t=3:=Fin.ext (by have :=t.isLt;omega)
      subst t
      simp [rawTopNativePriorQuarticLeafLabel432,rawTopNativePriorQuarticSecond432]
  right_inv v:=by
    funext i t
    by_cases h:t.val=0
    · have ht:t=rawTopNativePriorQuarticFirst432 j i:=Fin.ext h
      subst t
      simp [rawTopNativePriorQuarticLeafLabel432,rawTopNativePriorQuarticFirst432]
    · have hi:i=j:=by
        by_contra hh
        have ht:t.val<(if i=j then 2 else 1):=t.isLt
        simp only [if_neg hh] at ht
        omega
      subst i
      have ht:t.val=1:=by
        have hlt:t.val<2:=by simpa only [rawTopNativePriorQuarticLeafDegree432,if_pos rfl,if_true] using t.isLt
        omega
      have he:t=rawTopNativePriorQuarticSecond432 j:=Fin.ext ht
      subst t
      simp [rawTopNativePriorQuarticLeafLabel432,rawTopNativePriorQuarticSecond432]

def rawTopNativeActualC3PriorQuarticTensor432(bank:RawTopDirectC3Bank432)(x:X)(q:Fin 4→Q):ℝ:=
  ∑'a:RawTopActualC3Label432×(Fin 2→LiftVector),bank a.2 a.1.1 a.1.2*
    rawTopNativeC3PriorQuarticRootTensor432 N x a.2 a.1.1 a.1.2 q


end
theorem rawTopNativePriorQuarticFixedRootEventually432(x:LiftVector)(z:Fin 2→LiftVector)
    (f:Fin 3→HistTwo)(c:Fin 3→Fin 3)(q:Fin 4→RawTopNativeLiftedJetSlot432):
    ∃b:ℕ,∀n≥b,
      (let N:ℕ+:=⟨n+1,Nat.succ_pos n⟩;letI:NeZero N.val:=⟨N.ne_zero⟩
       rawTopNativeC3PriorQuarticRootTensor432 N (rawTopNativePeriodizeLiftSite432 (n:=N.val) x) z f c
         (fun t=>rawTopNativePeriodizeLiftJet432 (n:=N.val) (q t)))=
      (let N:ℕ+:=⟨b+1,Nat.succ_pos b⟩;letI:NeZero N.val:=⟨N.ne_zero⟩
       rawTopNativeC3PriorQuarticRootTensor432 N (rawTopNativePeriodizeLiftSite432 (n:=N.val) x) z f c
         (fun t=>rawTopNativePeriodizeLiftJet432 (n:=N.val) (q t))):=by
  classical
  let v:=fun (j i:Fin 3)(t:Fin (rawTopNativePriorQuarticLeafDegree432 j i))=>
    if t.val=0 then q (Fin.castAdd 1 i) else q 3
  have h(a:Fin 3×Fin 3):=rawTopNativeCrossPeriodCovPolarEventually432 (v a.1 a.2) x (rawTopDirectC3Route432 z a.2)
    (orderedFaceAxis (f a.2) 0) (orderedFaceAxis (f a.2) 1) (c a.2)
  choose P hP using h
  let B:=∑a:Fin 3×Fin 3,P a
  refine ⟨2*B,?_⟩
  intro n hn
  let N:ℕ+:=⟨n+1,Nat.succ_pos n⟩
  let M:ℕ+:=⟨2*B+1,Nat.succ_pos _⟩
  letI:NeZero N.val:=⟨N.ne_zero⟩
  letI:NeZero M.val:=⟨M.ne_zero⟩
  unfold rawTopNativeC3PriorQuarticRootTensor432 rawTopNativeC3PriorQuarticRootTensorTerm432
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.prod_congr rfl
  intro i _
  have hi:P (j,i)≤B:=Finset.single_le_sum (f:=P) (fun _ _=>Nat.zero_le _) (Finset.mem_univ (j,i))
  have hh:=hP (j,i) (n+1) (2*B+1) (by omega) (by omega)
  change rawTopNativePriorQuarticLeafTensor432 N _ z f c j i
      (rawTopNativePriorQuarticLeafLabel432 N j i (fun t=>rawTopNativePeriodizeLiftJet432 (n:=N.val) (q t)))=
    rawTopNativePriorQuarticLeafTensor432 M _ z f c j i
      (rawTopNativePriorQuarticLeafLabel432 M j i (fun t=>rawTopNativePeriodizeLiftJet432 (n:=M.val) (q t)))
  have heN:rawTopNativePriorQuarticLeafLabel432 N j i (fun t=>rawTopNativePeriodizeLiftJet432 (n:=N.val) (q t))=
      (fun t=>rawTopNativePeriodizeLiftJet432 (n:=N.val) (v j i t)):=by
    funext t
    unfold rawTopNativePriorQuarticLeafLabel432 v
    split <;> rfl
  have heM:rawTopNativePriorQuarticLeafLabel432 M j i (fun t=>rawTopNativePeriodizeLiftJet432 (n:=M.val) (q t))=
      (fun t=>rawTopNativePeriodizeLiftJet432 (n:=M.val) (v j i t)):=by
    funext t
    unfold rawTopNativePriorQuarticLeafLabel432 v
    split <;> rfl
  rw [heN,heM]
  exact hh

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativePriorQuarticSlotEquiv432
#print axioms Step17Source.Occupied.Marked.rawTopNativePriorQuarticFixedRootEventually432
