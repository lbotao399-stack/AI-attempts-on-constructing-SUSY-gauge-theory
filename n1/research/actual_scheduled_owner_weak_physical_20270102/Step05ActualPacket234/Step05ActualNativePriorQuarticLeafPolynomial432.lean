import Step05ActualNativePhysicalQuadraticPolynomial432
import Step05ActualNativePriorQuarticRootedMass432

/-! Exact original inherited C3 degree-four physical monomial.
Each of its three original numbered curvature factors has the
true degree 1 or 2 polynomial with its own physical basis slots.
The fourth numbered slot enters just the selected factor. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCanonicalLiftPath851
open scoped BigOperators
variable (N:ℕ+)
local instance priorQuartPolyN:NeZero N.val:=⟨N.ne_zero⟩
local notation "V"=>RawTopPhysicalPotential432 N.val
local notation "S"=>RawTopNativePhysicalJetSlot432 N.val

theorem rawTopNativePhysicalCovPolynomialDegreeOneTwo432(k:ℕ)(hk:k=1∨k=2)(A:V)(x:Site N.val)
    (p:List XuGap.ActualNativeSignedRootedPredictor851.Step)(i j:Fin 4)(c:Fin 3):
    rawTopPhysicalCovFaceCoeff432 A x p i j k c=
      ∑q:Fin k→S,rawTopNativePhysicalPolarized432
        (fun B:V=>rawTopPhysicalCovFaceCoeff432 B x p i j k c)
        (fun t=>rawTopNativePhysicalJetBasis432 (q t))*∏t:Fin k,A (q t).1 (q t).2:=by
  classical
  rcases hk with rfl|rfl
  · rw [rawTopNativePriorLeadingLeafPolynomial432 N A]
    let E:S≃(Fin 1→S):={
      toFun:=fun q _=>q
      invFun:=fun q=>q 0
      left_inv:=fun _=>rfl
      right_inv:=by intro q;funext t;fin_cases t;rfl}
    apply Fintype.sum_equiv E
    intro q
    rw [rawTopNativePriorLeadingLeafTensorEqPolar432]
    simp [E]
  · exact rawTopNativePhysicalQuadraticBasisPolynomial432 A x p i j c

theorem rawTopNativePriorQuarticLeafPolynomial432(A:V)(x:Site N.val)(z:Fin 2→LiftVector)
    (f:Fin 3→HistTwo)(c:Fin 3→Fin 3)(j i:Fin 3):
    rawTopDirectC3Leaf432 N A x z f c i (rawTopNativePriorQuarticLeafDegree432 j i)=
      ∑q:Fin (rawTopNativePriorQuarticLeafDegree432 j i)→S,
        rawTopNativePriorQuarticLeafTensor432 N x z f c j i q*∏t:Fin (rawTopNativePriorQuarticLeafDegree432 j i),A (q t).1 (q t).2:=by
  have hk:rawTopNativePriorQuarticLeafDegree432 j i=1∨rawTopNativePriorQuarticLeafDegree432 j i=2:=by
    unfold rawTopNativePriorQuarticLeafDegree432
    split <;> simp
  exact rawTopNativePhysicalCovPolynomialDegreeOneTwo432 N _ hk A x (rawTopDirectC3Route432 z i)
      (orderedFaceAxis (f i) 0) (orderedFaceAxis (f i) 1) (c i)

theorem rawTopNativePriorQuarticTermPolynomial432(A:V)(x:Site N.val)(z:Fin 2→LiftVector)
    (f:Fin 3→HistTwo)(c:Fin 3→Fin 3)(j:Fin 3):
    (∏i:Fin 3,rawTopDirectC3Leaf432 N A x z f c i (rawTopNativePriorQuarticLeafDegree432 j i))=
      ∑q:Fin 4→S,rawTopNativeC3PriorQuarticRootTensorTerm432 N x z f c j q*∏t:Fin 4,A (q t).1 (q t).2:=by
  classical
  let E:=rawTopNativePriorQuarticSlotEquiv432 N j
  let k:=rawTopNativePriorQuarticLeafDegree432 j
  have hL(i:Fin 3):rawTopDirectC3Leaf432 N A x z f c i (k i)=
      ∑q:Fin (k i)→S,rawTopNativePriorQuarticLeafTensor432 N x z f c j i q*∏t:Fin (k i),A (q t).1 (q t).2:=
    rawTopNativePriorQuarticLeafPolynomial432 N A x z f c j i
  have hProd:(∏i:Fin 3,rawTopDirectC3Leaf432 N A x z f c i (k i))=
      ∏i:Fin 3,∑q:Fin (k i)→S,rawTopNativePriorQuarticLeafTensor432 N x z f c j i q*∏t:Fin (k i),A (q t).1 (q t).2:=
    Finset.prod_congr rfl (fun i _=>hL i)
  change (∏i:Fin 3,rawTopDirectC3Leaf432 N A x z f c i (k i))=_
  rw [hProd,Fintype.prod_sum]
  symm
  apply Fintype.sum_equiv E
  intro q
  unfold rawTopNativeC3PriorQuarticRootTensorTerm432
  rw [rawTopNativePriorQuarticSlotWeight432 (N:=N) j (fun r:S=>A r.1 r.2) q,Finset.prod_mul_distrib]
  rfl

theorem rawTopNativePriorQuarticProductPolynomial432(A:V)(x:Site N.val)(z:Fin 2→LiftVector)
    (f:Fin 3→HistTwo)(c:Fin 3→Fin 3):
    (∑j:Fin 3,∏i:Fin 3,rawTopDirectC3Leaf432 N A x z f c i (if i=j then 2 else 1))=
      ∑q:Fin 4→S,rawTopNativeC3PriorQuarticRootTensor432 N x z f c q*∏t:Fin 4,A (q t).1 (q t).2:=by
  have h(j:Fin 3): (∏i:Fin 3,rawTopDirectC3Leaf432 N A x z f c i (if i=j then 2 else 1))=
      ∑q:Fin 4→S,rawTopNativeC3PriorQuarticRootTensorTerm432 N x z f c j q*∏t:Fin 4,A (q t).1 (q t).2:=by
    exact rawTopNativePriorQuarticTermPolynomial432 N A x z f c j
  simp_rw [h]
  rw [Finset.sum_comm]
  unfold rawTopNativeC3PriorQuarticRootTensor432
  simp_rw [Finset.sum_mul]
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativePriorQuarticLeafPolynomial432
#print axioms Step17Source.Occupied.Marked.rawTopNativePriorQuarticTermPolynomial432
#print axioms Step17Source.Occupied.Marked.rawTopNativePriorQuarticProductPolynomial432
