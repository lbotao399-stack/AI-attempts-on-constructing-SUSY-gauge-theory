import Step05ActualRawTopSignedSquareDecode432
import OriginalActualNativePermPath948

noncomputable section
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeSignedPathStokes948 XuGap.ActualNativePathEdit948
variable {n:ℕ}[NeZero n]

theorem rawTopPositiveSquareReverse432(U:Config n)(x:Site n)(i j:Fin 4):
    rawTopPositiveSquareGroup432 U x i j=
      (rawTopPositiveSquareGroup432 U x j i)⁻¹:=by
  unfold rawTopPositiveSquareGroup432
  group

theorem rawTopPositiveSquareDegenerate432(U:Config n)(x:Site n)(i:Fin 4):
    rawTopPositiveSquareGroup432 U x i i=1:=by
  unfold rawTopPositiveSquareGroup432
  group

/-- The true positive sorted plaquette, path to its lower
corner, and orientation sign. Degenerate plane excluded
from the curvature alphabet, its exact factor is one. -/
structure RawTopCanonicalSquareTag432 where
  route:List Step
  i:Fin 4
  j:Fin 4
  ordered:i<j
  positive:Bool

def rawTopCanonicalSquareTag432(f:RawTopAxialSwapFactor432):Option RawTopCanonicalSquareTag432:=
  let i:=rawTopSignedAxis432 f.s
  let j:=rawTopSignedAxis432 f.t
  let path:=f.pre++rawTopSignedSquareRebase432 f.s f.t
  let pos:=rawTopSignedPositive432 f.s==rawTopSignedPositive432 f.t
  if h : i < j then some ⟨path,i,j,h,pos⟩
  else if h : j < i then some ⟨path,j,i,h,!pos⟩
  else none

def rawTopCanonicalSquareValue432 (U:Config n)(x:Site n):Option RawTopCanonicalSquareTag432→SU2
  | none=>1
  | some f=>
    let a:=signedTransport U x f.route
    let y:=endSigned x f.route
    let p:=rawTopPositiveSquareGroup432 U y f.i f.j
    a*(if f.positive then p else p⁻¹)*a⁻¹

theorem rawTopCanonicalSquareValueExact432(U:Config n)(x:Site n)(f:RawTopAxialSwapFactor432):
    rawTopAxialSwapGroup432 U x f=rawTopCanonicalSquareValue432 U x
      (rawTopCanonicalSquareTag432 f):=by
  rw [rawTopSignedSquareDecodeExact432]
  unfold rawTopCanonicalSquareTag432 rawTopSquareDecodeGroup432
  dsimp
  by_cases hi:rawTopSignedAxis432 f.s < rawTopSignedAxis432 f.t
  · rw [dif_pos hi]
    cases hs:rawTopSignedPositive432 f.s <;> cases ht:rawTopSignedPositive432 f.t <;>
      simp [rawTopCanonicalSquareValue432,hs,ht]
  · rw [dif_neg hi]
    by_cases hj:rawTopSignedAxis432 f.t < rawTopSignedAxis432 f.s
    · rw [dif_pos hj]
      have hrev:=rawTopPositiveSquareReverse432 U
        (endSigned x (f.pre ++ rawTopSignedSquareRebase432 f.s f.t))
        (rawTopSignedAxis432 f.s) (rawTopSignedAxis432 f.t)
      cases hs:rawTopSignedPositive432 f.s <;> cases ht:rawTopSignedPositive432 f.t <;>
        simp [rawTopCanonicalSquareValue432,hs,ht,hrev]
    · rw [dif_neg hj]
      have hEq:rawTopSignedAxis432 f.s=rawTopSignedAxis432 f.t:=by
        exact le_antisymm (le_of_not_gt hj) (le_of_not_gt hi)
      simp [rawTopCanonicalSquareValue432,hEq,rawTopPositiveSquareDegenerate432]

/-- Choose the actual constructive same-lift program, before
evaluation of any field. The original padding is exactly
identity on the physical native path group. -/
def rawTopSameLiftChain432(p q:List Step)(h:SameLift p q):
    Chain (p++padding q) (q++padding p):=
  Classical.choose (perm_chain_count _ _ (padding_perm p q h))

theorem rawTopSameLiftFactorProduct432(U:Config n)(x:Site n)(p q:List Step)(h:SameLift p q):
    (((rawTopAxialChainFactors432 (rawTopSameLiftChain432 p q h)).map
      rawTopCanonicalSquareTag432).map (rawTopCanonicalSquareValue432 U x)).prod=
      signedTransport U x p*(signedTransport U x q)⁻¹:=by
  rw [List.map_map]
  have hh:rawTopCanonicalSquareValue432 U x ∘ rawTopCanonicalSquareTag432=
      rawTopAxialSwapGroup432 U x:=by
    funext f
    exact (rawTopCanonicalSquareValueExact432 U x f).symm
  rw [hh,rawTopAxialChainProduct432,pad_transport,pad_transport]

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopCanonicalSquareValueExact432
#print axioms Step17Source.Occupied.Marked.rawTopSameLiftFactorProduct432
