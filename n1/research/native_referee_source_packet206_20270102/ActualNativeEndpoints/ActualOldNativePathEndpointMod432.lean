import ActualOldNativeFirstPathShapes432
import ActualOldNativeFirstW1CorrectorCoarsePurePrice432
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualReplicaPlaquette851
open XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualNativeSignedPathStokes948
open scoped BigOperators Matrix
noncomputable section
set_option quotPrecheck false
variable {N:ℕ}[NeZero N]{I J K Read:Type}
def ActualOldNativePathEndpointMod432(A:ActualCountableColorPath I J Read)(f:I→NativeSite N)(g:J→NativeSite N):Prop:=
  ∀i j p,A.coeff i j p≠0→∀μ,g j μ=f i μ+(A.lift i j p μ:ZMod N)

namespace ActualOldNativePathEndpointMod432
theorem one [DecidableEq I](f:I→NativeSite N):
    ActualOldNativePathEndpointMod432 (ActualCountableColorPath.one : ActualCountableColorPath I I Read) f f:=by
  intro i j p hp μ
  have h:i=j:=by by_contra h;exact hp (by simp [ActualCountableColorPath.one,h])
  subst j
  simp [ActualCountableColorPath.one]
theorem mul {A:ActualCountableColorPath I J Read}{B:ActualCountableColorPath J K Read}
    {f:I→NativeSite N}{g:J→NativeSite N}{h:K→NativeSite N}
    (ha:ActualOldNativePathEndpointMod432 A f g)(hb:ActualOldNativePathEndpointMod432 B g h):
    ActualOldNativePathEndpointMod432 (A.mul B) f h:=by
  rintro i k ⟨j,p,q⟩ hp μ
  have hA:A.coeff i j p≠0:=by intro hA;apply hp;change A.coeff i j p*B.coeff j k q=0;rw [hA,zero_mul]
  have hB:B.coeff j k q≠0:=by intro hB;apply hp;change A.coeff i j p*B.coeff j k q=0;rw [hB,mul_zero]
  change h k μ=f i μ+((A.lift i j p μ+B.lift j k q μ:ℤ):ZMod N)
  rw [hb j k q hB μ,ha i j p hA μ,Int.cast_add,add_assoc]
theorem add {A B:ActualCountableColorPath I J Read}{f:I→NativeSite N}{g:J→NativeSite N}
    (ha:ActualOldNativePathEndpointMod432 A f g)(hb:ActualOldNativePathEndpointMod432 B f g):
    ActualOldNativePathEndpointMod432 (A.add B) f g:=by
  intro i j p hp
  cases p with
  | inl p=>exact ha i j p hp
  | inr p=>exact hb i j p hp
theorem scale {A:ActualCountableColorPath I J Read}{f:I→NativeSite N}{g:J→NativeSite N}
    (ha:ActualOldNativePathEndpointMod432 A f g)(c:ℂ):
    ActualOldNativePathEndpointMod432 (A.scale c) f g:=by
  intro i j p hp
  apply ha i j p
  intro he
  apply hp
  change c • A.coeff i j p=0
  rw [he,smul_zero]
theorem adj {A:ActualCountableColorPath I J Read}{f:I→NativeSite N}{g:J→NativeSite N}
    (ha:ActualOldNativePathEndpointMod432 A f g):
    ActualOldNativePathEndpointMod432 A.adj g f:=by
  intro j i p hp μ
  have hA:A.coeff i j p≠0:=by intro he;apply hp;change (A.coeff i j p)ᴴ=0;rw [he,Matrix.conjTranspose_zero]
  specialize ha i j p hA μ
  change f i μ=g j μ+((-(A.lift i j p μ):ℤ):ZMod N)
  rw [ha,Int.cast_neg,add_neg_cancel_right]
theorem pow [DecidableEq I]{A:ActualCountableColorPath I I Read}{f:I→NativeSite N}
    (ha:ActualOldNativePathEndpointMod432 A f f):∀k,ActualOldNativePathEndpointMod432 (A.pow k) f f
  | 0=>one f
  | k+1=>ha.mul (pow ha k)
theorem series(c:ℕ→ℂ){A:ℕ→ActualCountableColorPath I J Read}{f:I→NativeSite N}{g:J→NativeSite N}
    (ha:∀k,ActualOldNativePathEndpointMod432 (A k) f g):
    ActualOldNativePathEndpointMod432 (ActualCountableColorPath.series c A) f g:=by
  rintro i j ⟨k,p⟩ hp
  exact ((ha k).scale (c k)) i j p hp
end ActualOldNativePathEndpointMod432

theorem actualOldNativePathEndpointCanonical432
    {A:ActualCountableColorPath I J Read}{f:I→Site N}{g:J→Site N}
    (h:ActualOldNativePathEndpointMod432 A (fun i=>toNativeSite (f i)) (fun j=>toNativeSite (g j)))
    (i:I)(j:J)(p:A.Path i j)(hp:A.coeff i j p≠0):
    endSigned (f i) (canonicalRoute (A.lift i j p))=g j:=by
  apply siteCoordInjective
  intro μ
  change actualOldNativeCoord432 (endSigned (f i) (canonicalRoute (A.lift i j p))) μ=actualOldNativeCoord432 (g j) μ
  rw [actualOldNativeCoordEndSigned432,canonicalRoute_net]
  exact (h i j p hp μ).symm
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativePathEndpointCanonical432
