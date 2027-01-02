import ActualStationarySignedAxialIncidence432
import Mathlib.Tactic

/-! Exact centered signed axial incidence on the finite original
periodic gauge lattice, with explicit full winding when the
centered representative wraps. Companion to existing strict
actualStationarySignedAxialRow. Not an opaque historical alias. -/
noncomputable section
namespace XuGap.ActualStationarySignedAxialIncidence432
open ActualFiniteSU2OverlapU01 ActualNativeSignedRootedPredictor851
  ActualNativeSignedPathStokes948 ActualNativeAdditiveAxialCurl851
open scoped BigOperators
variable {n:ℕ}[NeZero n]

def firstStationaryAxisRun432(j:Fin 4)(d:ℤ):List Step:=
  if 0≤d then List.replicate d.toNat (.inl j)
  else List.replicate (-d).toNat (.inr j)

def firstStationaryAxisBefore432(d:Fin 4→ℤ)(j:Fin 4):List Step:=
  (((List.finRange 4).filter fun i=>i<j).map fun i=>firstStationaryAxisRun432 i (d i)).flatten

def firstStationaryAxisPre432(d:Fin 4→ℤ)(j:Fin 4):List Step:=
  firstStationaryAxisBefore432 d j++firstStationaryAxisRun432 j (d j)

def firstStationaryAxisTail432(d:Fin 4→ℤ)(j:Fin 4):List Step:=
  (((List.finRange 4).filter fun i=>j<i).map fun i=>firstStationaryAxisRun432 i (d i)).flatten

/-- Actual signed lower face prefix and sign; p is the full
root path up to the adjacent swap, not a re-canonicalized
shortest displacement and not the stored starting vertex
of a negative link. The overall sign is the negative
of the original signed-Stokes hit. -/
inductive FirstStationaryBasedKind432
  | face (μ ν:Fin 4)
  | winding (μ:Fin 4)

structure FirstStationaryBasedHit432 where
  prefix:List Step
  kind:FirstStationaryBasedKind432
  sign:ℤ

def firstStationaryAxisFaceHits432 (μ:Fin 4)(pre:List Step):
    List Step→List FirstStationaryBasedHit432
  | []=>[]
  | s::tail=>
    (match s with
      | .inl ν=>⟨pre,.face μ ν,-1⟩
      | .inr ν=>⟨pre++[.inr ν],.face μ ν,1⟩) ::
      firstStationaryAxisFaceHits432 μ (pre++[s]) tail

/-- Centered upper endpoint and exact original positive
wrap. Retain the FULL positive period at the earlier
prefix, never equate it to identity. -/
def firstStationaryAxisHits432(d:Fin 4→ℤ)(j:Fin 4)(period:ℕ)(lower:ℤ):
    List FirstStationaryBasedHit432:=
  firstStationaryAxisFaceHits432 j (firstStationaryAxisPre432 d j)
    (firstStationaryAxisTail432 d j)++
  if d j=lower+(period:ℤ)-1 then
    [⟨firstStationaryAxisBefore432 d j,.winding j,1⟩] else []

def firstStationaryBasedLinear432(a:Cochain n)(root:Site n):
    FirstStationaryBasedHit432→ℝ
  | ⟨pre,.face μ ν,s⟩=> (s:ℝ)*curl a (endSigned root pre) μ ν
  | ⟨pre,.winding μ,s⟩=>(s:ℝ)*signedAdditivePath a (endSigned root pre)
      (List.replicate n (.inl μ))

/-- Exact signed face part equals the negative existing
Stokes incidence, including repeated lower face reads. -/
theorem firstStationaryAxisFaceHits_eval432(a:Cochain n)(root:Site n)
    (μ:Fin 4)(pre tail:List Step):
    ((firstStationaryAxisFaceHits432 μ pre tail).map (firstStationaryBasedLinear432 a root)).sum =
      -((actualStationarySignedHits (endSigned root pre) (.inl μ) tail).map
        (StationarySquareHit.eval a)).sum:=by
  induction tail generalizing pre with
  | nil=>simp [firstStationaryAxisFaceHits432,actualStationarySignedHits]
  | cons s tail ih=>
    rcases s with ν|ν <;>
      simp only [firstStationaryAxisFaceHits432,actualStationarySignedHits,List.map_cons,List.sum_cons,
        firstStationaryBasedLinear432,actualStationarySignedSquare,StationarySquareHit.eval,
        endSigned_append,endSigned,stepEnd,signedAdditivePath] <;>
      rw [ih] <;> simp [endSigned_append,endSigned,stepEnd] <;> ring

theorem firstStationaryAxisFaceHits_length432(μ:Fin 4)(pre tail:List Step):
    (firstStationaryAxisFaceHits432 μ pre tail).length=tail.length:=by
  induction tail generalizing pre with
  | nil=>rfl
  | cons s tail ih=>cases s <;> simp [firstStationaryAxisFaceHits432,ih]

/-- Lift position of selected face or winding; complete
ordered path label, not merely an endpoint modulo n. -/
def firstStationaryBasedLoop432(period:ℕ)(h:FirstStationaryBasedHit432):List Step:=
  let loop:=match h.kind with
    | .face μ ν=>[.inl μ,.inl ν,.inr μ,.inr ν]
    | .winding μ=>List.replicate period (.inl μ)
  h.prefix++loop++h.prefix.reverse.map (fun s=>Sum.elim Sum.inr Sum.inl s)

end XuGap.ActualStationarySignedAxialIncidence432
