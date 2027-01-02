import Step05ActualNativePriorUnified432
import Step05ActualNativePhysicalJetRootMass432
import Step05ActualNativePhysicalJetPinnedRoots432
import Step05ActualNativePriorCubicTrilinear432

/-! Literal numbered tensor of inherited leading C3 and C4 leaves.
Each original transported first curvature is read on its own actual
basis slot, and products are on the same physical root. This is the
exact original unaveraged bank coefficient before root/cover sums.
No free new trilinear or quartic source is fitted. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCanonicalLiftPath851
open XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualNativeAdditiveAxialCurl851
open scoped BigOperators
variable (N:ℕ+)
local instance : NeZero N.val:=⟨N.ne_zero⟩
local notation "V"=>RawTopPhysicalPotential432 N.val
local notation "S"=>RawTopNativePhysicalJetSlot432 N.val

def rawTopNativePriorLeadingLeafTensor432(x:Site N.val)(p:List Step)(i j:Fin 4)(c:Fin 3)(q:S):ℝ:=
  rawTopPhysicalCovFaceCoeff432 (rawTopNativePhysicalJetBasis432 q) x p i j 1 c

def rawTopNativeC3PriorLeadingRootTensor432(x:Site N.val)(z:Fin 2→LiftVector)
    (f:Fin 3→HistTwo)(c:Fin 3→Fin 3)(q:Fin 3→S):ℝ:=
  ∏i:Fin 3,rawTopNativePriorLeadingLeafTensor432 N x (rawTopDirectC3Route432 z i)
    (orderedFaceAxis (f i) 0) (orderedFaceAxis (f i) 1) (c i) (q i)

def rawTopNativeC4PriorLeadingRootTensor432(x:Site N.val)(z:Fin 3→LiftVector)
    (f:Fin 4→HistTwo)(c:Fin 4→Fin 3)(q:Fin 4→S):ℝ:=
  ∏i:Fin 4,rawTopNativePriorLeadingLeafTensor432 N x (rawTopDirectC4Route432 z i)
    (orderedFaceAxis (f i) 0) (orderedFaceAxis (f i) 1) (c i) (q i)

theorem rawTopNativePriorLeadingLeafTensorEqPolar432(x:Site N.val)(p:List Step)(i j:Fin 4)(c:Fin 3)(q:S):
    rawTopNativePriorLeadingLeafTensor432 N x p i j c q=
    rawTopNativePhysicalPolarized432 (fun A:V=>rawTopPhysicalCovFaceCoeff432 A x p i j 1 c)
      (fun _:Fin 1=>rawTopNativePhysicalJetBasis432 q):=by
  classical
  unfold rawTopNativePriorLeadingLeafTensor432 rawTopNativePhysicalPolarized432
  have he:(Finset.univ:Finset (Finset (Fin 1)))={∅,{0}}:=by decide
  rw [he,Finset.sum_insert (by simp),Finset.sum_singleton]
  simp [rawTopPhysicalCovFaceCoeffOne432,curl]
  
theorem rawTopNativePriorLeadingLeafAbsent432(x:Site N.val)(p:List Step)(i j:Fin 4)(c:Fin 3)(q:S)
    (h:q.1∉rawTopNativeCovReadLinks432 x p i j):
    rawTopNativePriorLeadingLeafTensor432 N x p i j c q=0:=by
  rw [rawTopNativePriorLeadingLeafTensorEqPolar432]
  exact rawTopNativePhysicalCovPolarZeroOutside432 (fun _:Fin 1=>q) x p i j c 0 h

theorem rawTopNativeC3PriorLeadingTensorAbsent432(x:Site N.val)(z:Fin 2→LiftVector)
    (f:Fin 3→HistTwo)(c:Fin 3→Fin 3)(q:Fin 3→S)(s:Fin 3)
    (h:(q s).1∉rawTopNativeCovReadLinks432 x (rawTopDirectC3Route432 z s)
      (orderedFaceAxis (f s) 0) (orderedFaceAxis (f s) 1)):
    rawTopNativeC3PriorLeadingRootTensor432 N x z f c q=0:=by
  unfold rawTopNativeC3PriorLeadingRootTensor432
  exact Finset.prod_eq_zero (Finset.mem_univ s) (rawTopNativePriorLeadingLeafAbsent432 N x _ _ _ _ _ h)

theorem rawTopNativeC4PriorLeadingTensorAbsent432(x:Site N.val)(z:Fin 3→LiftVector)
    (f:Fin 4→HistTwo)(c:Fin 4→Fin 3)(q:Fin 4→S)(s:Fin 4)
    (h:(q s).1∉rawTopNativeCovReadLinks432 x (rawTopDirectC4Route432 z s)
      (orderedFaceAxis (f s) 0) (orderedFaceAxis (f s) 1)):
    rawTopNativeC4PriorLeadingRootTensor432 N x z f c q=0:=by
  unfold rawTopNativeC4PriorLeadingRootTensor432
  exact Finset.prod_eq_zero (Finset.mem_univ s) (rawTopNativePriorLeadingLeafAbsent432 N x _ _ _ _ _ h)
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativePriorLeadingLeafTensorEqPolar432
#print axioms Step17Source.Occupied.Marked.rawTopNativeC3PriorLeadingTensorAbsent432
#print axioms Step17Source.Occupied.Marked.rawTopNativeC4PriorLeadingTensorAbsent432
