import Step05ActualNativeCrossPeriodCovPolarEventually432
import Mathlib.Analysis.Normed.Group.Tannery
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCanonicalLiftPath851
open XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualNativeAdditiveAxialCurl851
open scoped BigOperators Topology
open Filter
section
variable (N:ℕ+)
local instance priorLeadLocal : NeZero N.val:=⟨N.ne_zero⟩
local notation "S"=>RawTopNativePhysicalJetSlot432 N.val
local notation "Q"=>RawTopNativePhysicalJetSlot432 N.val
local notation "V"=>RawTopPhysicalPotential432 N.val
local notation "X"=>Site N.val
theorem rawTopNativePriorLeadingLeafTensorEqPolar432(x:Site N.val)(p:List Step)(i j:Fin 4)(c:Fin 3)(q:S):
    rawTopNativePriorLeadingLeafTensor432 N x p i j c q=
    rawTopNativePhysicalPolarized432 (fun A:V=>rawTopPhysicalCovFaceCoeff432 A x p i j 1 c)
      (fun _:Fin 1=>rawTopNativePhysicalJetBasis432 q):=by
  classical
  unfold rawTopNativePriorLeadingLeafTensor432 rawTopNativePhysicalPolarized432
  have he:(Finset.univ:Finset (Finset (Fin 1)))={∅,{0}}:=by decide
  rw [he,Finset.sum_insert (by simp),Finset.sum_singleton]
  simp [rawTopPhysicalCovFaceCoeffOne432,curl]
  
def rawTopNativeActualC3PriorLeadingTensor432(bank:RawTopDirectC3Bank432)(x:X)(q:Fin 3→Q):ℝ:=
  ∑'a:RawTopActualC3Label432×(Fin 2→LiftVector),bank a.2 a.1.1 a.1.2*
    rawTopNativeC3PriorLeadingRootTensor432 N x a.2 a.1.1 a.1.2 q

def rawTopNativeActualC4PriorLeadingTensor432(bank:RawTopDirectC4Bank432)(x:X)(q:Fin 4→Q):ℝ:=
  ∑'a:RawTopActualC4Label432×(Fin 3→LiftVector),bank a.2 a.1.1 a.1.2*
    rawTopNativeC4PriorLeadingRootTensor432 N x a.2 a.1.1 a.1.2 q


theorem rawTopNativePriorLeadingLeafDirectBound432(x:Site N.val)(p:List Step)(i j:Fin 4)(c:Fin 3)(q:S):
    |rawTopNativePriorLeadingLeafTensor432 N x p i j c q|≤4:=by
  unfold rawTopNativePriorLeadingLeafTensor432
  rw [rawTopPhysicalCovFaceCoeffOne432]
  unfold curl
  have h(e:Link N.val):0≤rawTopNativePhysicalJetBasis432 q e c∧rawTopNativePhysicalJetBasis432 q e c≤1:=by
    unfold rawTopNativePhysicalJetBasis432
    split <;> norm_num
  rw [abs_le]
  constructor <;> linarith [(h (endSigned x p,i)).1,(h (endSigned x p,i)).2,
    (h (advance (endSigned x p) i,j)).1,(h (advance (endSigned x p) i,j)).2,
    (h (advance (endSigned x p) j,i)).1,(h (advance (endSigned x p) j,i)).2,
    (h (endSigned x p,j)).1,(h (endSigned x p,j)).2]

end
theorem rawTopNativePriorLeadingFixedRootEventually432(x:LiftVector)(z:Fin 2→LiftVector)
    (f:Fin 3→HistTwo)(c:Fin 3→Fin 3)(q:Fin 3→RawTopNativeLiftedJetSlot432):
    ∃b:ℕ,∀n≥b,
      (let N:ℕ+:=⟨n+1,Nat.succ_pos n⟩;letI:NeZero N.val:=⟨N.ne_zero⟩
       rawTopNativeC3PriorLeadingRootTensor432 N (rawTopNativePeriodizeLiftSite432 (n:=N.val) x) z f c
         (fun t=>rawTopNativePeriodizeLiftJet432 (n:=N.val) (q t)))=
      (let N:ℕ+:=⟨b+1,Nat.succ_pos b⟩;letI:NeZero N.val:=⟨N.ne_zero⟩
       rawTopNativeC3PriorLeadingRootTensor432 N (rawTopNativePeriodizeLiftSite432 (n:=N.val) x) z f c
         (fun t=>rawTopNativePeriodizeLiftJet432 (n:=N.val) (q t))):=by
  classical
  have h(i:Fin 3):=rawTopNativeCrossPeriodCovPolarEventually432 (k:=1) (fun _=>q i) x (rawTopDirectC3Route432 z i)
    (orderedFaceAxis (f i) 0) (orderedFaceAxis (f i) 1) (c i)
  choose P hP using h
  let B:=∑i:Fin 3,P i
  refine ⟨2*B,?_⟩
  intro n hn
  let N:ℕ+:=⟨n+1,Nat.succ_pos n⟩
  let M:ℕ+:=⟨2*B+1,Nat.succ_pos _⟩
  letI:NeZero N.val:=⟨N.ne_zero⟩
  letI:NeZero M.val:=⟨M.ne_zero⟩
  unfold rawTopNativeC3PriorLeadingRootTensor432
  apply Finset.prod_congr rfl
  intro i _
  rw [rawTopNativePriorLeadingLeafTensorEqPolar432,rawTopNativePriorLeadingLeafTensorEqPolar432]
  have hi:P i≤B:=Finset.single_le_sum (f:=P) (fun _ _=>Nat.zero_le _) (Finset.mem_univ i)
  exact hP i (n+1) (2*B+1) (by omega) (by omega)

theorem rawTopNativePriorLeadingC4FixedRootEventually432(x:LiftVector)(z:Fin 3→LiftVector)
    (f:Fin 4→HistTwo)(c:Fin 4→Fin 3)(q:Fin 4→RawTopNativeLiftedJetSlot432):
    ∃b:ℕ,∀n≥b,
      (let N:ℕ+:=⟨n+1,Nat.succ_pos n⟩;letI:NeZero N.val:=⟨N.ne_zero⟩
       rawTopNativeC4PriorLeadingRootTensor432 N (rawTopNativePeriodizeLiftSite432 (n:=N.val) x) z f c
         (fun t=>rawTopNativePeriodizeLiftJet432 (n:=N.val) (q t)))=
      (let N:ℕ+:=⟨b+1,Nat.succ_pos b⟩;letI:NeZero N.val:=⟨N.ne_zero⟩
       rawTopNativeC4PriorLeadingRootTensor432 N (rawTopNativePeriodizeLiftSite432 (n:=N.val) x) z f c
         (fun t=>rawTopNativePeriodizeLiftJet432 (n:=N.val) (q t))):=by
  classical
  have h(i:Fin 4):=rawTopNativeCrossPeriodCovPolarEventually432 (k:=1) (fun _=>q i) x (rawTopDirectC4Route432 z i)
    (orderedFaceAxis (f i) 0) (orderedFaceAxis (f i) 1) (c i)
  choose P hP using h
  let B:=∑i:Fin 4,P i
  refine ⟨2*B,?_⟩
  intro n hn
  let N:ℕ+:=⟨n+1,Nat.succ_pos n⟩
  let M:ℕ+:=⟨2*B+1,Nat.succ_pos _⟩
  letI:NeZero N.val:=⟨N.ne_zero⟩
  letI:NeZero M.val:=⟨M.ne_zero⟩
  unfold rawTopNativeC4PriorLeadingRootTensor432
  apply Finset.prod_congr rfl
  intro i _
  rw [rawTopNativePriorLeadingLeafTensorEqPolar432,rawTopNativePriorLeadingLeafTensorEqPolar432]
  have hi:P i≤B:=Finset.single_le_sum (f:=P) (fun _ _=>Nat.zero_le _) (Finset.mem_univ i)
  exact hP i (n+1) (2*B+1) (by omega) (by omega)


end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativePriorLeadingLeafTensorEqPolar432
#print axioms Step17Source.Occupied.Marked.rawTopNativePriorLeadingLeafDirectBound432
#print axioms Step17Source.Occupied.Marked.rawTopNativePriorLeadingFixedRootEventually432
#print axioms Step17Source.Occupied.Marked.rawTopNativePriorLeadingC4FixedRootEventually432
