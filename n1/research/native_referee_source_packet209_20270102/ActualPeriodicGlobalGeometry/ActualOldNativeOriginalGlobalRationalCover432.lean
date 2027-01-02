import Step05ActualOriginalCubes432
import Mathlib.Algebra.Order.Floor.Ring
namespace XuGap.ActualRepairRectCuts432
open ActualNativeFaceSelectorBall851 ActualRepairInstructionOrbit851
noncomputable section
variable {n:ℕ}[NeZero n]
local instance : Fintype PhysicalSignedTagGroup:=Fintype.ofFinite _
local instance (R:ℕ):DecidableEq (RecordDisplacement R):=Classical.decEq _
local instance : NeZero (384*n):=⟨by have hn:=NeZero.ne n;omega⟩

/-- The actual original cubes cover every rational lift, not only
native sites. Exact integral floors give the genuine physical site
modulo n, and the selected H-cover cube covers its full rational unit
cell. Translating back by the same period gives the original point. -/
theorem actualOriginalGlobalRationalCover432
    (H C0:ℕ)(hH:0<H)(hC:0<C0)(hRoom:2*C0*(16*4001^4+1)≤H)
    (a:DisplacementFields (n:=n) (384*(1000*H))×ScaledMarks n PhysicalSignedTagGroup)
    (ha:0 < instructionLaw (384*(1000*H)) a)(z:QPoint432):
    ∃P∈actualOriginalCubes432 H C0 hH hC hRoom a ha,periodicRectContains432 P z:=by
  let Z:Index:=fun j=>⌊z j⌋
  let x:Site n:=nativeDisplacement Z
  have hdiv:∀j,(n:ℤ)∣actualSiteLift432 x j-Z j:=by
    intro j
    apply (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp
    have hh:=congrFun (actualSiteLiftProjection432 x) j
    change (actualSiteLift432 x j:ZMod n)=(Z j:ZMod n) at hh
    exact hh.symm
  choose k hk using hdiv
  let q:=periodicPointShift432 n z k
  have hq:∀j,(actualSiteLift432 x j:ℚ)≤q j∧q j≤(actualSiteLift432 x j:ℚ)+1:=by
    intro j
    have h1:((actualSiteLift432 x j:ℤ):ℚ)-(Z j:ℚ)=
        (n:ℚ)*(k j:ℚ):=by exact_mod_cast hk j
    have hL:(Z j:ℚ)≤z j:=Int.floor_le _
    have hU:z j<(Z j:ℚ)+1:=Int.lt_floor_add_one _
    simp only [q,periodicPointShift432,periodShiftVector432,Int.cast_mul,Int.cast_natCast]
    constructor <;> linarith
  obtain ⟨P,hP,hQP⟩:=actualOriginalUnitCubeCovered432 H C0 hH hC hRoom a ha x q hq
  have h:=periodicContainsShift432 P q (-k) hQP
  have he:periodicPointShift432 n q (-k)=z:=by
    funext j
    simp [q,periodicPointShift432,periodShiftVector432,Pi.neg_apply,Int.cast_mul,Int.cast_neg]
  exact ⟨P,hP,by rwa [he] at h⟩

#print axioms actualOriginalGlobalRationalCover432
end
end XuGap.ActualRepairRectCuts432
