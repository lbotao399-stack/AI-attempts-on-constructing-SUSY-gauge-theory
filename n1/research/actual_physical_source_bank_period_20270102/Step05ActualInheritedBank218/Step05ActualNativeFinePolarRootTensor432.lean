import Step05ActualNativeJetRootAbsorption432
import Step05ActualNativeEllPolarizedCover432

/-! Actual original direct fine F row is the zero-transport
instance of the very same covariant physical tensor: only the
actual terminal four-face remains. No extra normalization.
Its numbered root and pin price is the already exact path mass. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualU1AdjointAlgebraU01
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCanonicalLiftPath851
open XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualGeneratedSeedGeometry851
open scoped BigOperators Matrix.Norms.L2Operator
variable {n m:ℕ}[NeZero n][NeZero m]
local instance finePolarMetric:PseudoMetricSpace (NativeSite m):=nativeCoarseMetric m
local notation "S"=>RawTopNativePhysicalJetSlot432 n
local notation "V"=>RawTopPhysicalPotential432 n

theorem rawTopNativeColorBasisReadIdentity432(a b:Fin 3):colorCoeff (colorBasis a) b=if a=b then 1 else 0:=by
  simpa [eq_comm] using colorCoeff_basis b a

theorem rawTopNativePhysicalCovNilCoeff432(A:V)(x:Site n)(i j:Fin 4)(k:ℕ)(c:Fin 3):
    rawTopPhysicalCovFaceCoeff432 A x [] i j k c=rawTopPhysicalFaceCoeff432 A x i j k c:=by
  classical
  unfold rawTopPhysicalCovFaceCoeff432
  rw [Finset.sum_eq_single 0]
  · simp only [rawTopPhysicalPathCoeff432,if_pos rfl,one_mul,endSigned, Nat.sub_zero]
    rw [Finset.sum_eq_single k]
    · simpa [rawTopPhysicalPathCoeff432] using rawTopPhysicalFaceLieRead432 A x i j k c
    · intro b hb hne
      have h:k-b≠0:=by have :=Finset.mem_range.mp hb;omega
      simp [rawTopPhysicalPathCoeff432,h]
    · simp
  · intro a ha hne
    simp [rawTopPhysicalPathCoeff432,hne]
  · simp

def rawTopNativeFinePolarTensor432{k:ℕ}(a:HistTwo)(c:Fin 3)(x:Site n)(v:Fin k→S):ℝ:=
  rawTopNativePhysicalPolarized432
    (fun A:V=>rawTopPhysicalFaceCoeff432 A x (orderedFaceAxis a 0) (orderedFaceAxis a 1) k c)
    (fun t=>rawTopNativePhysicalJetBasis432 (v t))

theorem rawTopNativeFinePolarRootPinMass432{k:ℕ}(L:ℕ)(hn:n=L*m)(η:ℝ)(hη:0<η)
    (a:HistTwo)(c:Fin 3):
    let ρ:=rawTopNativeJetAbsorbRate432 η k
    let B:=rawTopNativeJetTensorCap432 k c*rawTopNativeJetPolyCap432 k η*Real.exp (2*η)
    let w:=rawTopNativeEllPolarizedWeight432 (m:=m) L ρ
    (∀x:Site n,∑q:Fin k→S,w x q*|rawTopNativeFinePolarTensor432 a c x q|≤B)∧
    (∀s:Fin k,∀q0:S,(∑x:Site n,∑q:Fin k→S,if q s=q0 then
      w x q*|rawTopNativeFinePolarTensor432 a c x q| else 0)≤B):=by
  intro ρ B w
  have h:=rawTopNativePhysicalCovPolarAbsorbedMass432 (k:=k) (m:=m) L hn η hη []
    (orderedFaceAxis a 0) (orderedFaceAxis a 1) c
  have he(x:Site n)(q:Fin k→S):
      rawTopNativePhysicalPolarized432
       (fun A:V=>rawTopPhysicalCovFaceCoeff432 A x [] (orderedFaceAxis a 0) (orderedFaceAxis a 1) k c)
       (fun t=>rawTopNativePhysicalJetBasis432 (q t))=rawTopNativeFinePolarTensor432 a c x q:=by
    simp_rw [rawTopNativePhysicalCovNilCoeff432]
    rfl
  simp_rw [he] at h
  exact ⟨fun x=>by simpa [w,rawTopNativeEllPolarizedWeight432,B,mul_comm] using h.1 x,
    fun s q0=>by simpa [w,rawTopNativeEllPolarizedWeight432,B,mul_comm] using h.2 s q0⟩
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeColorBasisReadIdentity432
#print axioms Step17Source.Occupied.Marked.rawTopNativePhysicalCovNilCoeff432
#print axioms Step17Source.Occupied.Marked.rawTopNativeFinePolarRootPinMass432
