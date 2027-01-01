import ActualOccupiedInstructionPieceMarginalReceipts432
import OriginalActualRepairFiniteRecordDistinct851

/-! Actual original instruction record finite read geometry, not
independent individual colors. For r=1000H, h=384, literal color read
x+z radius hr and literal scaled auxiliary read hx+z' radius h²r.
Two complete records at distance >3hr have disjoint auxiliary
read sets and separated color windows for every bounded displacement.
This is before projection into output graph; actual determination
halo from repair extends these record-center lists separately. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open XuGap.ActualNativeFaceSelectorBall851 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualRepairInstructionOrbit851 XuGap.ActualRepairColorWord851
open scoped BigOperators
variable {n:ℕ}[NeZero n]
local instance : NeZero (384*n):=⟨by have h:=NeZero.ne n;omega⟩

/-- All actual potential color positions in the literal record; every
nonzero displacement in its own actual finite displacement roster
uses this complete read window. -/
def actualInstructionColorRecordSites (r:ℕ)(x:Index):Finset (NativeSite n):=by
  classical
  exact Finset.univ.image (fun z:RecordBall (384*r)=>nativeDisplacement (n:=n) (x+z.val))

def actualInstructionAuxRecordSites (r:ℕ)(x:Index):Finset (Site (384*n)):=by
  classical
  exact Finset.univ.image (fun z:RecordBall (384^2*r)=>
    nativeDisplacement (n:=384*n) (384•x+z.val))

/-- Actual finite color word read uses exactly the native torus
color field at x+z for that literal displacement. -/
theorem actualColorRecordPhysicalRead (r:ℕ)(a:DisplacementFields (n:=n) (384*r))
    (x:Index)(v:RecordDisplacement (384*r))(z:RecordBall (384*r)):
    finiteColorRead (384*r) (actualColorLift (384*r) a) x v z=
      actualCycleColor v.val.val (a v) (nativeDisplacement (n:=n) (x+z.val)):=by
  unfold finiteColorRead actualColorLift
  rw [dif_pos ⟨v.val.property,v.property⟩]
  rfl

theorem actualAuxRecordPhysicalRead {G:Type}(r:ℕ)(a:ScaledMarks n G)
    (x:Index)(z:RecordBall (384^2*r)):
    finiteAuxRead 384 (384^2*r) (actualAuxLift a) x z=
      a (nativeDisplacement (n:=384*n) (384•x+z.val)):=rfl

theorem actualColorRecordRadius (r:ℕ)(x:Index)(y:NativeSite n)
    (hy:y∈actualInstructionColorRecordSites (n:=n) r x):
    nativeSupDist (nativeDisplacement (n:=n) x) y≤384*r:=by
  classical
  obtain ⟨z,_,rfl⟩:=Finset.mem_image.mp hy
  apply Nat.find_min' (existsRadius _ _)
  refine ⟨z.val,?_,z.property⟩
  funext i
  simp [torusShift,nativeDisplacement,Pi.add_apply,Int.cast_add]

/-- Actual scaled mark overlap implies centers are ≤2hr apart on
the original native torus, including arbitrary winding representatives.
Proof exact modular integer cancellation: h divides the offset
difference, and d=(u-v)/h shifts original x to y modulo n. -/
theorem actualAuxRecordOverlapNear (r:ℕ)(x y:Index)
    (u v:RecordBall (384^2*r))
    (he:nativeDisplacement (n:=384*n) (384•x+u.val)=
      nativeDisplacement (n:=384*n) (384•y+v.val)):
    nativeSupDist (nativeDisplacement (n:=n) x) (nativeDisplacement (n:=n) y)≤2*384*r:=by
  classical
  have hd:∀i:Fin 4,∃k:ℤ,
      (384:ℤ)*(n:ℤ)*k=(384*(y i)+v.val i)-(384*(x i)+u.val i):=by
    intro i
    have hi:=congrFun he i
    change ((384*(x i)+u.val i:ℤ):ZMod (384*n))=
      ((384*(y i)+v.val i:ℤ):ZMod (384*n)) at hi
    obtain ⟨k,hk⟩:=(ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp hi
    exact ⟨k,by push_cast at hk; exact hk.symm⟩
  choose k hk using hd
  let d:Index:=fun i=>y i-x i-(n:ℤ)*k i
  have hdu:∀i,(384:ℤ)*d i=u.val i-v.val i:=by
    intro i
    dsimp[d]
    linear_combination - hk i
  apply Nat.find_min' (existsRadius _ _)
  refine ⟨d,?_,?_⟩
  · funext i
    unfold torusShift nativeDisplacement
    rw [←Int.cast_add]
    apply (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ n).mpr
    exact ⟨k i,by dsimp[d];ring⟩
  · intro i
    have hu:=abs_le.mp (u.property i)
    have hv:=abs_le.mp (v.property i)
    rw [abs_le]
    push_cast at hu hv ⊢
    have he:=hdu i
    omega

/-- Complete original auxiliary mark read windows of different
strictly 3hr-separated record centers are disjoint. -/
theorem actualAuxRecordSeparated (r:ℕ)(x y:Index)
    (h:3*384*r<nativeSupDist (nativeDisplacement (n:=n) x) (nativeDisplacement (n:=n) y)):
    Disjoint (actualInstructionAuxRecordSites (n:=n) r x)
      (actualInstructionAuxRecordSites (n:=n) r y):=by
  classical
  rw [Finset.disjoint_left]
  intro z hx hy
  obtain ⟨u,_,hu⟩:=Finset.mem_image.mp hx
  obtain ⟨v,_,hv⟩:=Finset.mem_image.mp hy
  have hb:=actualAuxRecordOverlapNear r x y u v (hu.trans hv.symm)
  omega

/-- Actual different records separated >3hr imply their color
read windows are separated >hr, stronger than no adjacency in
any eligible displacement cycle with ||v||∞≤hr. -/
theorem actualColorRecordSeparated (r:ℕ)(x y:Index)(p q:NativeSite n)
    (h:3*384*r<nativeSupDist (nativeDisplacement (n:=n) x) (nativeDisplacement (n:=n) y))
    (hp:p∈actualInstructionColorRecordSites (n:=n) r x)
    (hq:q∈actualInstructionColorRecordSites (n:=n) r y):384*r<nativeSupDist p q:=by
  by_contra! hh
  have h1:=actualColorRecordRadius r x p hp
  have h2:=actualColorRecordRadius r y q hq
  have h3:=XuGap.ActualNativeOwnerFineCount851.nativeSupTriangle
    (nativeDisplacement (n:=n) x) p q
  have h4:=XuGap.ActualNativeOwnerFineCount851.nativeSupTriangle
    (nativeDisplacement (n:=n) x) q (nativeDisplacement (n:=n) y)
  rw [XuGap.ActualNativeOwnerFineCount851.nativeSupSymm q
    (nativeDisplacement (n:=n) y)] at h4
  omega

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualColorRecordPhysicalRead
#print axioms Step17Source.Occupied.HardTwo.actualAuxRecordOverlapNear
#print axioms Step17Source.Occupied.HardTwo.actualColorRecordSeparated
