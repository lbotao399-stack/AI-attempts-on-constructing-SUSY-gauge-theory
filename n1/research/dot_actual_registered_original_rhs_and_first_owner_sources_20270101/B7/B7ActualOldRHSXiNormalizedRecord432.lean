import B7ActualOldRHSXiPhysicalSample432
import OriginalActualRepairFiniteRecordDistinct851

/-! Actual RHS ξ normalized finite record. Native oriented
axis permutation on indices acts contravariantly in the
existing signedAxis pullback; use inverse oriented
permutation for the covariant spatial action compatible
with LEFT multiplication of auxiliary marks. Source only. -/
namespace Step17Source.Occupied.Marked
open XuGap.ActualRepairInstructionOrbit851
open XuGap.ActualNativeFaceSelectorBall851
noncomputable section
local instance : Fintype PhysicalSignedTagGroup:=Fintype.ofFinite _

/-- Commutation with the actual opposite-axis involution
implies the first projection is a genuine permutation. -/
def actualOldRHSOrientedToAxisPerm432(g:axisSymmetryGroup):Equiv.Perm (Fin 4):=
  Equiv.ofBijective (fun j=>(g.val (j,false)).1) (by
    apply Finite.injective_iff_bijective.mp
    intro i j h
    have hc:g.val*oppositeAxis=oppositeAxis*g.val:=by
      have hc:=Subgroup.mem_centralizer_iff.mp g.property oppositeAxis (by simp)
      exact hc.symm
    have hComm:g.val (j,true)=oppositeAxis (g.val (j,false)):=by
      exact congrFun (congrArg DFunLike.coe hc) (j,false)
    by_cases hs:(g.val (i,false)).2=(g.val (j,false)).2
    · have he:g.val (i,false)=g.val (j,false):=Prod.ext h hs
      exact congrArg Prod.fst (g.val.injective he)
    · have he:g.val (i,false)=g.val (j,true):=by
        rw [hComm]
        apply Prod.ext h
        simpa [oppositeAxis] using (Bool.eq_not_of_ne hs)
      exact False.elim (by have he:=g.val.injective he; simp at he))

def actualOldRHSOrientedToSigns432(g:axisSymmetryGroup):Fin 4→Bool:=
  fun j=>(g.val (j,false)).2

def actualOldRHSSpatial432(g:PhysicalSignedTagGroup):Index→+Index:=
  signedAxis (actualOldRHSOrientedToAxisPerm432 g.1⁻¹)
    (actualOldRHSOrientedToSigns432 g.1⁻¹)

/-- The finite record uses g_x inverse to normalize its center
mark to identity. The spatial arguments transform by the
inverse of this normalizing action, namely A_(g_x); original
ORBIT numbering is retained, not overwritten. -/
variable {n:ℕ}[NeZero n](r:ℕ)
variable (a:DisplacementFields (n:=n) (384*r))
variable (m:ScaledMarks n PhysicalSignedTagGroup)

def actualOldRHSCenterMark432(x:Index):PhysicalSignedTagGroup:=
  actualAuxLift m (384•x)

abbrev ActualOldRHSFiniteColorRecord432:Type:=
  RecordDisplacement (384*r)→RecordBall (384*r)→Fin 4

abbrev ActualOldRHSFiniteMarkRecord432:Type:=
  RecordBall (384^2*r)→PhysicalSignedTagGroup

def actualOldRHSNormalizedColor432(x:Index):ActualOldRHSFiniteColorRecord432 r:=
  let s:=actualOldRHSSpatial432 (actualOldRHSCenterMark432 m x)
  fun v z=>actualColorLift (384*r) a (s v.val.val) (x+s z.val)

def actualOldRHSNormalizedMark432(x:Index):ActualOldRHSFiniteMarkRecord432 r:=
  let g:=actualOldRHSCenterMark432 m x
  let s:=actualOldRHSSpatial432 g
  fun z=>g⁻¹*actualAuxLift m (384•x+s z.val)

/-- Canonical finite record under exact original group action:
two records agree iff their original orbit classes agree
(mathematical source note). A fixed original numbering
transports to this equivalent canonical representation.
The actual number is not a new random site variable. -/
def actualOldRHSNormalizedRecord432(x:Index):
    ActualOldRHSFiniteColorRecord432 r×ActualOldRHSFiniteMarkRecord432 r:=
  (actualOldRHSNormalizedColor432 r a m x,actualOldRHSNormalizedMark432 r m x)

theorem actualOldRHSNormalizedCenterMark432(x:Index)
    (z:RecordBall (384^2*r))(hz:z.val=0):
    actualOldRHSNormalizedMark432 r m x z=1:=by
  unfold actualOldRHSNormalizedMark432
  simp [hz,actualOldRHSCenterMark432]

end
end Step17Source.Occupied.Marked
