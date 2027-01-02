import ActualNativePhysicalStrongJetConditional432
import ActualNativeBareProjectionFieldBudget432
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualNativeFaceSelectorBall851
open scoped BigOperators Matrix ENNReal
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1800000
variable {m0:ℕ}[NeZero m0]{I Read:Type}[DecidableEq I]
variable {f:I→NativeSite m0}{s:Read→NativeSite m0}{a:ℝ}
variable {D T:ActualCountableColorPath I I Read}

def actualNativePhysicalBareGroupedTermReach432
    (d:ActualNativePhysicalPathReach432 D f f s a)(t:ActualNativePhysicalPathReach432 T f f s a)(k j r:ℕ):
    ActualNativePhysicalPathReach432 (actualNativeBareGroupedTerm432 D T k j r) f f s a:=
  actualNativePhysicalReachIf432 (r<k) ((d.pow j).mul (t.pow r)) (actualNativePhysicalReachZero432 f f s a)

def actualNativePhysicalBareGroupedInnerReach432
    (d:ActualNativePhysicalPathReach432 D f f s a)(t:ActualNativePhysicalPathReach432 T f f s a)(k j:ℕ):
    ActualNativePhysicalPathReach432 (actualNativeBareGroupedInner432 D T k j) f f s a:=
  ActualNativePhysicalPathReach432.series (fun r=>(signCoeff (j*k+r):ℂ)) (actualNativePhysicalBareGroupedTermReach432 d t k j)

def actualNativePhysicalBareGroupedSignReach432
    (d:ActualNativePhysicalPathReach432 D f f s a)(t:ActualNativePhysicalPathReach432 T f f s a)(k:ℕ):
    ActualNativePhysicalPathReach432 (actualNativeBareGroupedSign432 D T k) f f s a:=
  ActualNativePhysicalPathReach432.series (fun _=>1) (actualNativePhysicalBareGroupedInnerReach432 d t k)

def actualNativePhysicalBareRemainderScaledBudget432 (b c q0 q1 q2:ℝ≥0∞)(j r:ℕ):ActualNativeJetTriple432:=
  let B:=actualNativeBareRemainderJetBudget432 b c q0 q1 q2 r
  let w:ℝ≥0∞:=(1/2)^j
  (w*B.1,w*B.2.1,w*B.2.2)

theorem actualNativePhysicalStrongBareGroupedTerm432
    (d:ActualNativePhysicalPathReach432 D f f s a)(t:ActualNativePhysicalPathReach432 T f f s a)
    (P:ActualNativeCommonPathJetEnvelope432 D)(Q:ActualNativeCommonPathJetEnvelope432 T)(ν:ℝ)
    (b c q0 q1 q2:ℝ≥0∞)(k j r:ℕ)
    (hd:ActualNativePhysicalStrongJetBudget432 d P ν (1/4,b,c))(ht:ActualNativePhysicalStrongJetBudget432 t Q ν (q0,q1,q2)):
    ActualNativePhysicalStrongJetBudget432 (actualNativePhysicalBareGroupedTermReach432 d t k j r)
      (actualNativeBareGroupedTermEnvelope432 D T P Q k j r) ν
      (if r<k then actualNativePhysicalBareRemainderScaledBudget432 b c q0 q1 q2 j r else (0,0,0)):=by
  let w:ℝ≥0∞:=(1/2)^j
  let v:=actualNativePathJetRecurrence432 q0 q1 q2 r
  have hD:=ActualNativePhysicalStrongJetBudget432.pow d P ν (1/4,b,c) hd j
  have hT:=ActualNativePhysicalStrongJetBudget432.pow t Q ν (q0,q1,q2) ht r
  have hRec:=actualNativeQuarterPathJetRecurrence432 b c j
  have hD':ActualNativePhysicalStrongJetBudget432 (d.pow j) (actualNativePathPowCommonJetEnvelope432 D P j) ν (w,4*b*w,(4*c+32*b^2)*w):=
    ActualNativePhysicalStrongJetBudget432.mono _ _ _ _ _ hD hRec.1 hRec.2.1 hRec.2.2
  have hM:=ActualNativePhysicalStrongJetBudget432.mul _ _ _ _ _ _ _ hD' hT
  have hM':ActualNativePhysicalStrongJetBudget432 ((d.pow j).mul (t.pow r))
      (actualNativePathCommonJetMul432 (D.pow j) (T.pow r) (actualNativePathPowCommonJetEnvelope432 D P j) (actualNativePathPowCommonJetEnvelope432 T Q r)) ν
      (actualNativePhysicalBareRemainderScaledBudget432 b c q0 q1 q2 j r):=by
    convert hM using 1
    dsimp [actualNativePhysicalBareRemainderScaledBudget432,actualNativeBareRemainderJetBudget432,ActualNativeJetTriple432.mul,w,v]
    congr 1
    congr 1 <;> ring
  exact ActualNativePhysicalStrongJetBudget432.conditional (r<k) _ _ _ _ _ _ _ hM'
    (ActualNativePhysicalStrongJetBudget432.zero f f s a ν)

theorem actualNativePhysicalStrongBareGroupedInner432
    (d:ActualNativePhysicalPathReach432 D f f s a)(t:ActualNativePhysicalPathReach432 T f f s a)
    (P:ActualNativeCommonPathJetEnvelope432 D)(Q:ActualNativeCommonPathJetEnvelope432 T)(ν:ℝ)
    (b c q0 q1 q2:ℝ≥0∞)(k j:ℕ)
    (hd:ActualNativePhysicalStrongJetBudget432 d P ν (1/4,b,c))(ht:ActualNativePhysicalStrongJetBudget432 t Q ν (q0,q1,q2)):
    let B:=actualNativeBareRemainderJetBudget432 b c q0 q1 q2
    let w:ℝ≥0∞:=(1/2)^j
    ActualNativePhysicalStrongJetBudget432 (actualNativePhysicalBareGroupedInnerReach432 d t k j)
      (actualNativeBareGroupedInnerEnvelope432 D T P Q k j) ν
      ((∑r∈Finset.range k,(B r).1)*w,(∑r∈Finset.range k,(B r).2.1)*w,(∑r∈Finset.range k,(B r).2.2)*w):=by
  intro B w
  have h:=ActualNativePhysicalStrongJetBudget432.truncatedSeries (actualNativePhysicalBareGroupedTermReach432 d t k j)
    (actualNativeBareGroupedTermEnvelope432 D T P Q k j) ν k (actualNativePhysicalBareRemainderScaledBudget432 b c q0 q1 q2 j)
    (fun r=>(signCoeff (j*k+r):ℂ)) (fun r=>actualOldNativeBareSignCoeffNorm432 (j*k+r))
    (fun r=>actualNativePhysicalStrongBareGroupedTerm432 d t P Q ν b c q0 q1 q2 k j r hd ht)
  simpa only [actualNativePhysicalBareRemainderScaledBudget432,actualNativePhysicalBareGroupedInnerReach432,actualNativeBareGroupedInnerEnvelope432,actualNativeBareGroupedInner432,←Finset.mul_sum,B,w,mul_comm] using h

theorem actualNativePhysicalStrongBareGroupedSign432
    (d:ActualNativePhysicalPathReach432 D f f s a)(t:ActualNativePhysicalPathReach432 T f f s a)
    (P:ActualNativeCommonPathJetEnvelope432 D)(Q:ActualNativeCommonPathJetEnvelope432 T)(ν:ℝ)
    (b c q0 q1 q2:ℝ≥0∞)(k:ℕ)
    (hd:ActualNativePhysicalStrongJetBudget432 d P ν (1/4,b,c))(ht:ActualNativePhysicalStrongJetBudget432 t Q ν (q0,q1,q2)):
    let B:=actualNativeBareRemainderJetBudget432 b c q0 q1 q2
    ActualNativePhysicalStrongJetBudget432 (actualNativePhysicalBareGroupedSignReach432 d t k)
      (actualNativeBareGroupedSignEnvelope432 D T P Q k) ν
      (2*∑r∈Finset.range k,(B r).1,2*∑r∈Finset.range k,(B r).2.1,2*∑r∈Finset.range k,(B r).2.2):=by
  intro B
  exact ActualNativePhysicalStrongJetBudget432.series (actualNativePhysicalBareGroupedInnerReach432 d t k)
    (actualNativeBareGroupedInnerEnvelope432 D T P Q k) ν
    (∑r∈Finset.range k,(B r).1,∑r∈Finset.range k,(B r).2.1,∑r∈Finset.range k,(B r).2.2) (fun _=>1) (by simp)
    (fun j=>actualNativePhysicalStrongBareGroupedInner432 d t P Q ν b c q0 q1 q2 k j hd ht)
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualNativePhysicalStrongBareGroupedTerm432
#print axioms Step17Source.Occupied.Marked.actualNativePhysicalStrongBareGroupedInner432
#print axioms Step17Source.Occupied.Marked.actualNativePhysicalStrongBareGroupedSign432
