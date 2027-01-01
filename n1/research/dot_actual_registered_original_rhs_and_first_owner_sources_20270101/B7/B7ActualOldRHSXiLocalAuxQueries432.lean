import B7ActualOldRHSXiPhysicalSample432
import B7ActualOldRHSXiNormalizedRecord432
import B7ActualOldRHSXiRectangularSubdivision432
import OriginalActualRepairScheduleLocalReads851

/-! Original direct RHS ξ local finite auxiliary query roster.
For each truly queried physical site center, decode every
actual color-window position to its SAME cyclic coset and
position, and every actual scaled auxiliary offset. Keep
the real color/mark fields as one sample. No reading all
letters of a cycle merely because one coordinate occurs. -/
namespace Step17Source.Occupied.Marked
open XuGap.ActualRepairInstructionOrbit851 XuGap.ActualNativeFaceSelectorBall851
open scoped BigOperators
noncomputable section
variable {n:ℕ}[NeZero n](r:ℕ)
local instance : NeZero (384*n):=⟨by have hn:=NeZero.ne n;omega⟩
local instance : DecidableEq (RecordDisplacement (384*r)):=Classical.decEq _
local notation "C"=>ActualOldRHSPhysicalCycle432 n r
local instance : DecidableEq C:=Classical.decEq _
local notation "Q"=>Σc:C,Fin (actualOldRHSPhysicalCycleLen432 n r c)

/-- One genuine original color read. Note the site coordinate
in its actual torus residue and the actual true directed v. -/
def actualOldRHSColorQueryKey432
    (x:Site n)(v:RecordDisplacement (384*r))(z:RecordBall (384*r)):Q:=
  let p:=(cycleEquiv v.val.val).symm (x+nativeDisplacement z.val)
  ⟨⟨v,p.1⟩,p.2⟩

def actualOldRHSColorWindowQueries432(x:Site n):Finset Q:=
  (Finset.univ:Finset (RecordDisplacement (384*r)×RecordBall (384*r))).image
    fun vz=>actualOldRHSColorQueryKey432 r x vz.1 vz.2

/-- Literal scaled lifted mark window. Different integer
representatives give the same residue because scaling
a period n gives 384n, the true mark torus period. -/
def actualOldRHSMarkQueryKey432(x:Site n)(z:RecordBall (384^2*r)):Site (384*n):=
  nativeDisplacement (384•actualOldRHSPhysicalLift432 x+z.val)
def actualOldRHSMarkWindowQueries432(x:Site n):Finset (Site (384*n)):=
  (Finset.univ:Finset (RecordBall (384^2*r))).image fun z=>actualOldRHSMarkQueryKey432 r x z

variable (centers:Finset (Site n))
def actualOldRHSColorCompleteQueries432:Finset Q:=
  centers.biUnion (actualOldRHSColorWindowQueries432 r)
def actualOldRHSMarkCompleteQueries432:Finset (Site (384*n)):=
  centers.biUnion (actualOldRHSMarkWindowQueries432 r)

variable (a:DisplacementFields (n:=n) (384*r))
def actualOldRHSColorQueryValue432(k:Q):Fin 4:=
  a k.1.1 k.1.2 k.2

theorem actualOldRHSColorQueryRead432(x:Site n)(v:RecordDisplacement (384*r))
    (z:RecordBall (384*r)):
    actualOldRHSColorQueryValue432 r a (actualOldRHSColorQueryKey432 r x v z)=
      actualCycleColor v.val.val (a v) (x+nativeDisplacement z.val):=rfl

/-- Read completeness for original site's full untransformed
color and mark record. Its canonical normalization uses
these same arguments permuted by the actual center mark. -/
theorem actualOldRHSColorCompleteRead432
    (x:Site n)(hx:x∈centers)(v:RecordDisplacement (384*r))(z:RecordBall (384*r)):
    actualOldRHSColorQueryKey432 r x v z∈actualOldRHSColorCompleteQueries432 r centers:=by
  exact Finset.mem_biUnion.mpr ⟨x,hx,Finset.mem_image.mpr
    ⟨(v,z),Finset.mem_univ _,rfl⟩⟩

theorem actualOldRHSMarkCompleteRead432
    (x:Site n)(hx:x∈centers)(z:RecordBall (384^2*r)):
    actualOldRHSMarkQueryKey432 r x z∈actualOldRHSMarkCompleteQueries432 r centers:=by
  exact Finset.mem_biUnion.mpr ⟨x,hx,Finset.mem_image.mpr
    ⟨z,Finset.mem_univ _,rfl⟩⟩

end
end Step17Source.Occupied.Marked
