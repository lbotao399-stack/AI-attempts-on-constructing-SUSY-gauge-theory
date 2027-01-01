import Step05ActualNativeFineClassicalUnified432
import Step05ActualNativePolarAbsentSlot432

/-! Physical ordered path Taylor support with exact original
stored positive and negative links. The actual first/second/third/fourth transported
face coefficient depends only on the literal path and face
occurrences, including repetitions. No analytic inference. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCanonicalLiftPath851
open XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualNativeSignedPathStokes948
open scoped Matrix BigOperators
variable {n:ℕ}[NeZero n]
local notation "V" => RawTopPhysicalPotential432 n

def rawTopNativeStoredRead432(x:Site n)(s:Step):Link n:=
  match s with | .inl j=>(x,j) | .inr j=>(retreat x j,j)

def rawTopNativeOrderedReadLinks432(x:Site n):List Step→List (Link n)
  | []=>[]
  | s::p=>rawTopNativeStoredRead432 x s::rawTopNativeOrderedReadLinks432 (stepEnd x s) p

theorem rawTopNativeOrderedReadLinksLength432(x:Site n)(p:List Step):
    (rawTopNativeOrderedReadLinks432 x p).length=p.length:=by
  induction p generalizing x with
  | nil=>rfl
  | cons s p ih=>simp [rawTopNativeOrderedReadLinks432,ih]

theorem rawTopNativePhysicalPathCoeffSupport432(A B:V)(x:Site n)(p:List Step)
    (hAB:∀l∈rawTopNativeOrderedReadLinks432 x p,∀c,A l c=B l c)(k:ℕ):
    rawTopPhysicalPathCoeff432 A x p k=rawTopPhysicalPathCoeff432 B x p k:=by
  induction p generalizing x k with
  | nil=>rfl
  | cons s p ih=>
    have hRead:rawTopPhysicalSignedMatrix432 A x s=rawTopPhysicalSignedMatrix432 B x s:=by
      have h:=hAB (rawTopNativeStoredRead432 x s) (by simp [rawTopNativeOrderedReadLinks432])
      have he:rawTopPhysicalStoredMatrix432 A (rawTopNativeStoredRead432 x s)=rawTopPhysicalStoredMatrix432 B (rawTopNativeStoredRead432 x s):=by
        unfold rawTopPhysicalStoredMatrix432
        exact Finset.sum_congr rfl (fun c _=>by rw [h c])
      cases s with
      | inl j=>exact he
      | inr j=>exact congrArg Neg.neg he
    have hp:∀l∈rawTopNativeOrderedReadLinks432 (stepEnd x s) p,∀c,A l c=B l c:=by
      intro l hl c
      exact hAB l (by simp [rawTopNativeOrderedReadLinks432,hl]) c
    simp only [rawTopPhysicalPathCoeff432,hRead]
    apply Finset.sum_congr rfl
    intro a _
    rw [ih (stepEnd x s) hp (k-a)]

def rawTopNativeCovReadLinks432(x:Site n)(p:List Step)(i j:Fin 4):List (Link n):=
  rawTopNativeOrderedReadLinks432 x p++
    rawTopNativeOrderedReadLinks432 (endSigned x p) (rawTopPhysicalFaceRoute432 i j)

theorem rawTopNativeCovReadLinksLength432(x:Site n)(p:List Step)(i j:Fin 4):
    (rawTopNativeCovReadLinks432 x p i j).length=p.length+4:=by
  simp [rawTopNativeCovReadLinks432,rawTopNativeOrderedReadLinksLength432,rawTopPhysicalFaceRoute432]

theorem rawTopNativePhysicalCovCoeffSupport432(A B:V)(x:Site n)(p:List Step)(i j:Fin 4)
    (hAB:∀l∈rawTopNativeCovReadLinks432 x p i j,∀c,A l c=B l c)(k:ℕ)(c:Fin 3):
    rawTopPhysicalCovFaceCoeff432 A x p i j k c=rawTopPhysicalCovFaceCoeff432 B x p i j k c:=by
  have hPath(l:Link n)(hl:l∈rawTopNativeOrderedReadLinks432 x p)(c:Fin 3):A l c=B l c:=
    hAB l (by simp [rawTopNativeCovReadLinks432,hl]) c
  have hFace(l:Link n)(hl:l∈rawTopNativeOrderedReadLinks432 (endSigned x p) (rawTopPhysicalFaceRoute432 i j))(c:Fin 3):A l c=B l c:=
    hAB l (by simp [rawTopNativeCovReadLinks432,hl]) c
  have hF(n:ℕ):rawTopPhysicalFaceLieCoeff432 A (endSigned x p) i j n=
      rawTopPhysicalFaceLieCoeff432 B (endSigned x p) i j n:=by
    unfold rawTopPhysicalFaceLieCoeff432 rawTopPhysicalFaceCoeff432
    rw [rawTopNativePhysicalPathCoeffSupport432 A B _ _ hFace]
  unfold rawTopPhysicalCovFaceCoeff432
  simp_rw [rawTopNativePhysicalPathCoeffSupport432 A B x p hPath,hF]

/-- The literal original numbered physical potential polarization formula.
This source is copied exactly, but named here for coimport hygiene. -/
def rawTopNativePhysicalPolarized432 {k:ℕ}(P:V→ℝ)(A:Fin k→V):ℝ:=
  (∑S:Finset (Fin k),(-1:ℝ)^(k-S.card)*P (fun e c=>∑j∈S,A j e c))/(Nat.factorial k:ℝ)

theorem rawTopNativePhysicalCovPolarAbsent432{k:ℕ}(A:Fin k→V)(s:Fin k)
    (x:Site n)(p:List Step)(i j:Fin 4)(c:Fin 3)
    (hAbsent:∀l∈rawTopNativeCovReadLinks432 x p i j,∀a,A s l a=0):
    rawTopNativePhysicalPolarized432 (fun B=>rawTopPhysicalCovFaceCoeff432 B x p i j k c) A=0:=by
  classical
  let P:=fun S:Finset (Fin k)=>rawTopPhysicalCovFaceCoeff432 (fun e a=>∑t∈S,A t e a) x p i j k c
  have hP(S:Finset (Fin k))(hs:s∉S):P (insert s S)=P S:=by
    unfold P
    apply rawTopNativePhysicalCovCoeffSupport432
    intro l hl a
    rw [Finset.sum_insert hs,hAbsent l hl a,zero_add]
  unfold rawTopNativePhysicalPolarized432
  change (∑S:Finset (Fin k),(-1:ℝ)^(k-S.card)*P S)/_ =0
  rw [rawTopNativePolarAbsentSlot432 s P hP,zero_div]

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativePhysicalCovCoeffSupport432
#print axioms Step17Source.Occupied.Marked.rawTopNativePhysicalCovPolarAbsent432
