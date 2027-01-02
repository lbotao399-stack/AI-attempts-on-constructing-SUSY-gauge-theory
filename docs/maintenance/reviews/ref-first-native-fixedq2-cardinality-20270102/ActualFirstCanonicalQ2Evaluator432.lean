import ActualFirstExactQ2Core432
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Canonical complete physical reference predictor, independent
of opaque protected selected-table imports. All site/step data
are definitionally copied literal original native finite
geometry in the companion leaf. No full selected-table
adapter or fixed stationary force replay asserted. -/
noncomputable section
namespace ActualFirstExactQ2Core432
open scoped BigOperators

theorem patchLift_bounds (L J:ℕ)(x:PatchSlot L J)(i:Fin 4):
    -(patchHalf L J:ℤ)≤patchLift L J x i ∧
      patchLift L J x i≤(patchHalf L J:ℤ):=by
  have hx:=(x i).isLt
  unfold patchSide at hx
  unfold patchLift
  omega

theorem offset_bound (L J:ℕ)(d:OffsetChoice L J)(i:Fin 4):
    -((J*L:ℕ):ℤ)≤offset L J d i ∧
      offset L J d i≤((J*L:ℕ):ℤ):=by
  have hb (j:Fin J):
      -(L:ℤ)≤(((d j i).val:ℤ)-(((L-1)/2:ℕ):ℤ)) ∧
        (((d j i).val:ℤ)-(((L-1)/2:ℕ):ℤ))≤(L:ℤ):=by
    have hd:=(d j i).isLt
    have hh:(L-1)/2≤L:=by omega
    omega
  constructor
  · unfold offset
    calc
      -((J*L:ℕ):ℤ)=∑j:Fin J,-(L:ℤ):=by simp
      _≤_:=Finset.sum_le_sum (fun j _=>(hb j).1)
  · unfold offset
    calc
      _≤∑j:Fin J,(L:ℤ):=Finset.sum_le_sum (fun j _=>(hb j).2)
      _=((J*L:ℕ):ℤ):=by simp

theorem offset_patch_bound (L J:ℕ)(d:OffsetChoice L J)(i:Fin 4):
    -(patchHalf L J:ℤ)≤offset L J d i ∧
      offset L J d i≤(patchHalf L J:ℤ):=by
  have h:=offset_bound L J d i
  have hh:J*L≤patchHalf L J:=by unfold patchHalf;exact Nat.mul_le_mul_right L (by omega)
  omega

def patchFromLift (L J:ℕ)(z:LiftVector)
    (h:∀i,-(patchHalf L J:ℤ)≤z i ∧ z i≤(patchHalf L J:ℤ)):PatchSlot L J:=
  fun i=>⟨Int.toNat ((patchHalf L J:ℤ)+z i),by
    have hi:=h i
    unfold patchSide
    omega⟩

theorem patchFromLift_lift (L J:ℕ)(z:LiftVector)
    (h:∀i,-(patchHalf L J:ℤ)≤z i ∧ z i≤(patchHalf L J:ℤ)):
    patchLift L J (patchFromLift L J z h)=z:=by
  funext i
  have hi:=h i
  unfold patchLift patchFromLift
  simp only
  rw [Int.toNat_of_nonneg (by omega)]
  omega

def patchMember (L J:ℕ)(d:OffsetChoice L J):PatchSlot L J:=
  patchFromLift L J (offset L J d) (offset_patch_bound L J d)

theorem patchMember_lift (L J:ℕ)(d:OffsetChoice L J):
    patchLift L J (patchMember L J d)=offset L J d:=
  patchFromLift_lift L J _ _

/-- Literal original axis/coordinate order routes, including inverse
stored predecessor for a negative lift. -/
def axisRoute (j:Fin 4)(z:ℤ):List Step:=
  List.replicate z.natAbs (if z<0 then Sum.inr j else Sum.inl j)
def canonicalRoute (z:LiftVector):List Step:=
  axisRoute 0 (z 0)++axisRoute 1 (z 1)++axisRoute 2 (z 2)++axisRoute 3 (z 3)
def orderedRoute (σ:FrameOrder)(z:LiftVector):List Step:=
  axisRoute (σ 0) (z (σ 0))++axisRoute (σ 1) (z (σ 1))++
    axisRoute (σ 2) (z (σ 2))++axisRoute (σ 3) (z (σ 3))

variable {n:ℕ}[NeZero n]
def fixedFrame (L J:ℕ)(root:Site n):FrameRoutes n (PatchSlot L J) FrameOrder where
  site x:=endSigned root (canonicalRoute (patchLift L J x))
  pair x y o:=orderedRoute o (patchLift L J y-patchLift L J x)
  weight _:=1/24

theorem pairWeight_normalized (L J:ℕ)(root:Site n):
    (∑o:FrameOrder,(fixedFrame L J root).weight o)=1:=by
  norm_num [fixedFrame,FrameOrder,Fintype.card_perm,Nat.factorial]

/-- Exact physically rooted canonical predictor through degree two.
A and B are the degree-one and degree-two actual MID cochains;
use B=0 for intrinsic soft second homogeneous coefficient.
Its output pair is the actual normalized quaternion mean's
logarithmic degree-one and degree-two vectors. -/
def fixedPredictor (L J:ℕ)(rL rR:Site n)(axis:Fin 4)
    (A B:ColorCochain n):Lie3×Lie3:=
  let WL:=fixedFrame L J rL
  let WR:=fixedFrame L J rR
  let rt:=patchRoot L J
  let ell1:=fun d:OffsetChoice L J=>
    let x:=patchMember L J d
    connectorOne (rootOne WL A rt x)
      (pathOne A (WL.site x) (List.replicate L (.inl axis)))
      (rootOne WR A rt x)
  let ell2:=fun d:OffsetChoice L J=>
    let x:=patchMember L J d
    connectorTwo (rootOne WL A rt x)
      (pathOne A (WL.site x) (List.replicate L (.inl axis)))
      (rootOne WR A rt x)
      (rootTwo WL A B rt x)
      (pathTwo A B (WL.site x) (List.replicate L (.inl axis)))
      (rootTwo WR A B rt x)
  (∑d:OffsetChoice L J,((1:ℝ)/(L:ℝ)^(4*J)) • ell1 d,
    ∑d:OffsetChoice L J,((1:ℝ)/(L:ℝ)^(4*J)) • ell2 d)

end ActualFirstExactQ2Core432

#print axioms ActualFirstExactQ2Core432.patchMember_lift
#print axioms ActualFirstExactQ2Core432.pairWeight_normalized
