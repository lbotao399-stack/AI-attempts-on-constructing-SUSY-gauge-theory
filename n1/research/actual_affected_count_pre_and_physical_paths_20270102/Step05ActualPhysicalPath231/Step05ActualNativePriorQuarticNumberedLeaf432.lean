import Step05ActualNativePriorLeadingCoverMass432
import Step05ActualNativePhysicalQuadraticLeaf432

/-! The actual C3 quartic contribution has exactly one original
curvature leaf of degree two, the other two degree one. The four
numbered external slots are the three old leaf positions plus the
one new occurrence. Repeated stored labels remain separate. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCanonicalLiftPath851
open XuGap.ActualNativeSignedRootedPredictor851
open scoped BigOperators
variable (N:ℕ+)
local instance : NeZero N.val:=⟨N.ne_zero⟩
local notation "V"=>RawTopPhysicalPotential432 N.val
local notation "S"=>RawTopNativePhysicalJetSlot432 N.val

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

theorem rawTopNativeC3PriorQuarticLeafAbsent432(x:Site N.val)(z:Fin 2→LiftVector)
    (f:Fin 3→HistTwo)(c:Fin 3→Fin 3)(j i:Fin 3)(q:Fin (rawTopNativePriorQuarticLeafDegree432 j i)→S)
    (s:Fin (rawTopNativePriorQuarticLeafDegree432 j i))
    (h:(q s).1∉rawTopNativeCovReadLinks432 x (rawTopDirectC3Route432 z i) (orderedFaceAxis (f i) 0) (orderedFaceAxis (f i) 1)):
    rawTopNativePriorQuarticLeafTensor432 N x z f c j i q=0:=by
  exact rawTopNativePhysicalCovPolarZeroOutside432 q x (rawTopDirectC3Route432 z i)
    (orderedFaceAxis (f i) 0) (orderedFaceAxis (f i) 1) (c i) s h
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativePriorQuarticSlotEquiv432
#print axioms Step17Source.Occupied.Marked.rawTopNativeC3PriorQuarticLeafAbsent432
