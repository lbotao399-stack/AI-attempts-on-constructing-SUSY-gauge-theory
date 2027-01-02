import ActualFirstRawMIDPhysicalUltraCore432
import OriginalActualGeneratedSeedGeometry851
import OriginalActualReplicaParent851
import Mathlib.Data.Nat.ModEq
import ActualOldNativeSignedPhysicalFieldRead432
import ActualProtectedRecordGeometryCore432
import ActualOldOriginalReverseRouteCore432
import ActualFirstLocalSameLiftLinearGap432
import ActualProtectedRecordRootedLinearCore432
import OriginalActualNativeGroupedPathPrice851
import ActualFirstSharedSiteBondRecordCore432
import ActualRegisteredPositiveFaceCore432
/-! Anchor-backed exact original physical declaration/proof body coimport; only internal imports removed. B1 exact thin route certificate avoids original broad diagonal duplicate; original strict ultra core imported rather than repeated. -/

/-! Exact retained source body ActualFirstHardCompoundCrossingRebound432 from first-hard-native-ultra -/

/-! Reentry of the exact original source-only ActualFirstHardCompoundCrossing432
through current strict actual first-mid coordinate reindex. Only missing
upstream definitions hardMidParent/FineLink/compoundNativeParent restored
verbatim from root independently strict first-card-anchor source. Never
coimport that isolated duplicate Paper/siteEquiv ecology.
Literal first hard-two→centered MID parent positive advance.
Hard crossing flag uses odd-root parity (including wrap), then the
already compiled original centered parentAdvance. Both flags are
formed from actual coordinates before reduction; do not infer a
crossing from modular endpoint inequality at a degenerate period. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open Step17Source.Occupied.Reindex
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualReplicaParent851
variable (N M:ℕ+)(L:ℕ)
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : NeZero (N*2).val:=⟨(N*2).ne_zero⟩

/-- Exact positive hard parity crossing, derived from the odd
root parent floor((x+2N−1)/2), not floor(x/2). -/
def actualFirstHardCrosses432 (x:Paper.Lattice (N*2))(j:Fin 4):Prop:=
  2∣(x j).val+(2*N.val-1)+1

instance (x:Paper.Lattice (N*2))(j:Fin 4):Decidable (actualFirstHardCrosses432 N x j):=by
  unfold actualFirstHardCrosses432
  infer_instance

theorem actualFirstHardMidParentAdvance432 (x:Paper.Lattice (N*2))(j i:Fin 4):
    hardMidParent N (x+Paper.unitStep j) i=
      hardMidParent N x i+(if j=i ∧ actualFirstHardCrosses432 N x j then 1 else 0):=by
  classical
  by_cases he:j=i
  · subst i
    unfold hardMidParent actualFirstHardCrosses432
    have hA(a:ℕ):a+2*N.val-1=a+(2*N.val-1):=by have hp:=N.pos;omega
    simp_rw [hA]
    simp only [Pi.add_apply,Paper.unitStep,Pi.single_eq_same,true_and]
    let a:ℕ:=(x j).val
    let c:ℕ:=2*N.val-1
    have hn:(N*2).val=2*N.val:=by change N.val*2=2*N.val;omega
    have h1:1<(N*2).val:=by rw [hn];have hp:=N.pos;omega
    have hv:(x j+1).val=(a+1)%(2*N.val):=by
      rw [ZMod.val_add,show (1:ZMod (N*2).val).val=1 from by simpa only [Nat.cast_one] using ZMod.val_natCast_of_lt h1]
      simp only [a,hn]
    have hseam:(((a+1)%(2*N.val)+c)/2)%N.val=((a+c+1)/2)%N.val:=by
      rw [quotientSeam]
      congr 2
      omega
    rw [hv]
    change ((((a+1)%(2*N.val)+c)/2:ℕ):ZMod N.val)=
      (((a+c)/2:ℕ):ZMod N.val)+(if 2∣a+c+1 then 1 else 0)
    rw [←ZMod.natCast_mod _ N.val,hseam,ZMod.natCast_mod,Nat.succ_div]
    by_cases h:2∣a+c+1 <;> simp [h]
  · have hx:(x+Paper.unitStep (N:=N*2) j : Paper.Lattice (N*2)) i=x i:=by
      change x i+(Pi.single j (1:ZMod (N*2).val) : Fin 4→ZMod (N*2).val) i=x i
      rw [Pi.single_eq_of_ne (Ne.symm he)]
      exact add_zero _
    unfold hardMidParent
    rw [hx]
    simp [he]

/-- The actual hard parent advances precisely by the hard parity
flag, with its exact physical axis, before the soft stage. -/
theorem actualFirstHardMidParentStep432 (x:Paper.Lattice (N*2))(j:Fin 4):
    hardMidParent N (x+Paper.unitStep j)=
      if actualFirstHardCrosses432 N x j then hardMidParent N x+Paper.unitStep j else hardMidParent N x:=by
  by_cases h:actualFirstHardCrosses432 N x j
  · rw [if_pos h]
    funext i
    rw [actualFirstHardMidParentAdvance432]
    by_cases he:j=i
    · subst i; simp [h,Paper.unitStep]
    · simp [h,he,Paper.unitStep,Pi.single_apply,Ne.symm he]
  · rw [if_neg h]
    funext i
    rw [actualFirstHardMidParentAdvance432]
    simp [h]

/-- Actual compound crossing is the genuine hard crossing AND the
original native centered MID crossing. The hard parent in the
second factor is the real same physical parent, not a rotated or
uncentered predecessor. -/
def actualFirstCompoundCrosses432 (cutN:Paper.Lattice N)(x:Paper.Lattice (N*2))(j:Fin 4):Prop:=
  actualFirstHardCrosses432 N x j ∧
    crosses L ((siteEquiv N cutN).symm (hardMidParent N x)) j

noncomputable instance (cutN:Paper.Lattice N)(x:Paper.Lattice (N*2))(j:Fin 4):
    Decidable (actualFirstCompoundCrosses432 N L cutN x j):=Classical.dec _

/-- Actual centered final parent is the original physical
compoundNativeParent (no additional author cut translation in
the stationary B chart). -/
def actualFirstCenteredCompoundParent432 (cutN:Paper.Lattice N)(x:Paper.Lattice (N*2)):Paper.Lattice M:=
  compoundNativeParent N M L cutN x

/-- Positive raw hard fine edge has same true final parent or the
true positive coarse neighbor according to BOTH actual flags. -/
theorem actualFirstCompoundParentStep432 (cutN:Paper.Lattice N)(hNM:N.val=L*M.val)
    (x:Paper.Lattice (N*2))(j:Fin 4):
    actualFirstCenteredCompoundParent432 N M L cutN (x+Paper.unitStep j)=
      if actualFirstCompoundCrosses432 N L cutN x j then
        actualFirstCenteredCompoundParent432 N M L cutN x+Paper.unitStep j
      else actualFirstCenteredCompoundParent432 N M L cutN x:=by
  classical
  have he:=actualFirstHardMidParentStep432 N x j
  by_cases hh:actualFirstHardCrosses432 N x j
  · rw [if_pos hh] at he
    let v:Site N.val:=(siteEquiv N cutN).symm (hardMidParent N x)
    have hmid:(siteEquiv N cutN).symm (hardMidParent N x+Paper.unitStep j)=advance v j:=by
      apply (siteEquiv N cutN).injective
      rw [Equiv.apply_symm_apply,advance_equal]
      simp [v]
    unfold actualFirstCenteredCompoundParent432 compoundNativeParent actualFirstCompoundCrosses432
    rw [he,hmid]
    by_cases hs:crosses L v j
    · rw [if_pos ⟨hh,hs⟩]
      funext i
      rw [parentAdvance L hNM v j i]
      by_cases hj:j=i
      · subst i; simp [hs,Paper.unitStep]; rfl
      · simp [hj,hs,Paper.unitStep,Pi.single_apply,Ne.symm hj]; rfl
    · rw [if_neg (fun h=>hs h.2)]
      funext i
      rw [parentAdvance L hNM v j i]
      simp [hs]; rfl
  · rw [if_neg hh] at he
    unfold actualFirstCenteredCompoundParent432 compoundNativeParent actualFirstCompoundCrosses432
    rw [he]
    simp [hh]

/-- Actual lifted crossing classification: first take the genuine
coordinate flag, then name the physical centered output bond.
This remains meaningful if a short modular period aliases endpoints. -/
def actualFirstCrossingBond432 (cutN:Paper.Lattice N)(e:FineLink N):Option (Paper.Lattice M×Fin 4):=
  if actualFirstCompoundCrosses432 N L cutN e.1 e.2 then
    some (actualFirstCenteredCompoundParent432 N M L cutN e.1,e.2) else none

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualFirstHardMidParentAdvance432
#print axioms Step17Source.Occupied.HardTwo.actualFirstCompoundParentStep432

/-! Exact retained source body ActualFirstNativeOddHardSiteTwice432 from first-hard-native-ultra -/

/-! True original Paper odd hard site map, same native physical
cut reindex. Positive one MID step is exactly two raw physical
stored unit steps, including short-period wrap. -/
namespace Step17Source.Occupied.HardTwo
open Step17Source.Occupied.Reindex
open XuGap.ActualFiniteSU2OverlapU01
noncomputable section
variable (N:ℕ+)
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero (N*2).val:=⟨(N*2).ne_zero⟩

theorem actualFirstOddHardSiteTwice432(y:Paper.Lattice N)(i:Fin 4):
    Paper.fineSite (y+Paper.unitStep i)=
      Paper.fineSite y+Paper.unitStep i+Paper.unitStep i:=by
  funext j
  by_cases h:i=j
  · subst j
    have hv:((y i+1):ZMod N.val).val=((y i).val+1)%N.val:=by
      rw [←ZMod.val_natCast]
      congr 1
      push_cast
      simp
    have hm:2*(((y i).val+1)%N.val)+1 ≡ 2*((y i).val+1)+1 [MOD (N*2).val]:=by
      rw [show (N*2).val=2*N.val by change N.val*2=2*N.val;omega]
      exact ((Nat.mod_modEq ((y i).val+1) N.val).mul_left' 2).add_right 1
    have hc:((2*(((y i).val+1)%N.val)+1:ℕ):ZMod (N*2).val)=
      ((2*((y i).val+1)+1:ℕ):ZMod (N*2).val):=by
      exact (ZMod.natCast_eq_natCast_iff _ _ _).2 hm
    simp only [Paper.fineSite,Pi.add_apply,Paper.unitStep,Pi.single_eq_same,hv]
    rw [hc]
    simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_one]
    ring
  · have hx:(y+Paper.unitStep (N:=N) i : Paper.Lattice N) j=y j:=by
      change y j+(Pi.single i (1:ZMod N.val) : Fin 4→ZMod N.val) j=y j
      rw [Pi.single_eq_of_ne (Ne.symm h)]
      exact add_zero _
    have hf:(Paper.unitStep (N:=N*2) i : Paper.Lattice (N*2)) j=0:=by
      change (Pi.single i (1:ZMod (N*2).val):Fin 4→ZMod (N*2).val) j=0
      exact Pi.single_eq_of_ne (Ne.symm h) _
    change ((2*((y+Paper.unitStep (N:=N) i : Paper.Lattice N) j).val+1:ℕ):ZMod (N*2).val)=
      (Paper.fineSite y) j+Paper.unitStep (N:=N*2) i j+Paper.unitStep (N:=N*2) i j
    rw [hx,hf,add_zero,add_zero]
    rfl

theorem actualFirstNativeHardRootStepTwice432(cutF:Paper.Lattice (N*2))(cutN:Paper.Lattice N)
    (y:Site N.val)(i:Fin 4):
    (siteEquiv (N*2) cutF).symm (Paper.fineSite (siteEquiv N cutN (advance y i)))=
      advance (advance ((siteEquiv (N*2) cutF).symm (Paper.fineSite (siteEquiv N cutN y))) i) i:=by
  apply (siteEquiv (N*2) cutF).injective
  rw [Equiv.apply_symm_apply,advance_equal N cutN,actualFirstOddHardSiteTwice432,
    advance_equal (N*2) cutF,advance_equal (N*2) cutF,Equiv.apply_symm_apply]

end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualFirstNativeHardRootStepTwice432

/-! Exact retained source body ActualFirstSignedPhysicalStoreCore432 from first-hard-native-ultra -/
/-! Exact literal B7 actual first signed physical native stored map
declaration split. Same hard centered pivot fineSite(centerMID), same
actual signed orientation/permutation and negative predecessor.
No numerical raw likelihood or fitted read. This isolated graph must
not coimport the full original B7 declaring identical names. -/
namespace Step17Source.Occupied.HardTwo
open Step17Source.Occupied.Reindex Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01
noncomputable section
abbrev ActualFirstSignedChannel432:=ActualOldNativeSignedPhysicalChannel432

def actualFirstSignedSite432{K:ℕ+}(h:ActualFirstSignedChannel432)(x:Paper.Lattice K):Paper.Lattice K:=
  fun j=>let i:=h.1.symm j
    if h.2 i then x i else -(x i)

variable (N:ℕ+)
def actualFirstSignedFineSiteAt432(h:ActualFirstSignedChannel432)(center:Paper.Lattice N)
    (x:Paper.Lattice (N*2)):Paper.Lattice (N*2):=
  Paper.fineSite center+actualFirstSignedSite432 h (x-Paper.fineSite center)

def actualFirstSignedFineStoredAt432(h:ActualFirstSignedChannel432)(center:Paper.Lattice N)
    (e:Paper.Lattice (N*2)×Fin 4):Paper.Lattice (N*2)×Fin 4:=
  let y:=actualFirstSignedFineSiteAt432 N h center e.1
  let j:=h.1 e.2
  (if h.2 e.2 then y else y-Paper.unitStep j,j)

def actualFirstSignedFinePullFieldAt432(h:ActualFirstSignedChannel432)(center:Paper.Lattice N)
    (U:Paper.GaugeField (N*2)):Paper.GaugeField (N*2):=
  fun e=>if h.2 e.2 then U (actualFirstSignedFineStoredAt432 N h center e)
    else (U (actualFirstSignedFineStoredAt432 N h center e))⁻¹

local instance : NeZero (N*2).val:=⟨(N*2).ne_zero⟩
variable (cutF:Paper.Lattice (N*2))(center:Paper.Lattice N)(h:ActualFirstSignedChannel432)

def actualFirstSignedFineNativeStored432(e:Link (N*2).val):Link (N*2).val:=
  let q:=actualFirstSignedFineStoredAt432 N h center (siteEquiv (N*2) cutF e.1,e.2)
  ((siteEquiv (N*2) cutF).symm q.1,q.2)


end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualFirstSignedFineNativeStored432

/-! Exact retained source body ActualFirstNativeFinEquivCast432 from first-hard-native-ultra -/

namespace Step17Source.Occupied.Reindex
open XuGap.ActualFiniteSU2OverlapU01
noncomputable section
theorem finEquiv_cast {n:ℕ}[NeZero n](x:Fin n):
    ZMod.finEquiv n x=(x.val:ZMod n):=by
  cases n with
  | zero=>exact (NeZero.ne 0 rfl).elim
  | succ n=>
    apply ZMod.val_injective
    rw [ZMod.val_natCast_of_lt x.isLt]
    rfl
end
end Step17Source.Occupied.Reindex

#print axioms Step17Source.Occupied.Reindex.finEquiv_cast

/-! Exact retained source body ActualOldOrderedFrameRouteCertificate432 from src -/
namespace Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativePathEdit948 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualPhysicalFlatSymbolEntry851
open scoped BigOperators
noncomputable section
theorem reverseGaugeRouteAppend (p q:List Step):
    reverseGaugeRoute (p++q)=reverseGaugeRoute q++reverseGaugeRoute p:=by
  induction p with
  | nil=>simp [reverseGaugeRoute]
  | cons s p ih=>simp [reverseGaugeRoute,ih,List.append_assoc]

theorem reverseGaugeRouteReplicate (k:ℕ)(s:Step):
    reverseGaugeRoute (List.replicate k s)=List.replicate k (reverseStep s):=by
  induction k with
  | zero=>rfl
  | succ k ih=>
    rw [List.replicate_succ,reverseGaugeRoute,ih,List.replicate_succ']

theorem actualReverseAxisRoute (j:Fin 4)(z:ℤ):
    reverseGaugeRoute (axisRoute j z)=axisRoute j (-z):=by
  unfold axisRoute
  rw [reverseGaugeRouteReplicate]
  by_cases hz:z=0
  · subst z; simp
  · by_cases hn:z<0
    · have hp:¬ -z<0:=by omega
      simp [hn,hp,reverseStep,Int.natAbs_neg] <;> omega
    · have hp:-z<0:=by omega
      simp [hn,hp,reverseStep,Int.natAbs_neg] <;> omega

def reverseOrder4:FrameOrder:=
  (Equiv.swap (0:Fin 4) 3).trans (Equiv.swap (1:Fin 4) 2)
@[simp] theorem reverseOrder4_0:reverseOrder4 0=3:=by decide
@[simp] theorem reverseOrder4_1:reverseOrder4 1=2:=by decide
@[simp] theorem reverseOrder4_2:reverseOrder4 2=1:=by decide
@[simp] theorem reverseOrder4_3:reverseOrder4 3=0:=by decide

def actualReverseOrder (σ:FrameOrder):FrameOrder:=reverseOrder4.trans σ

theorem actualOrderedRouteReverse (σ:FrameOrder)(z:LiftVector):
    reverseGaugeRoute (actualOrderedLiftRoute σ z)=
      actualOrderedLiftRoute (actualReverseOrder σ) (-z):=by
  simp [actualOrderedLiftRoute,actualReverseOrder,reverseGaugeRouteAppend,
    actualReverseAxisRoute,List.append_assoc]

theorem actualOrderedRouteSelf (σ:FrameOrder):actualOrderedLiftRoute σ 0=[]:=by
  simp [actualOrderedLiftRoute,axisRoute]


variable {n:ℕ}[NeZero n]
variable {I J:Type}[Fintype I][Nonempty I][DecidableEq I][Fintype J]
variable (W:ActualFramePairRoutes n I J)
structure ActualFrameRouteCertificate where
  preliminaryEnds:∀x,endSigned W.root (W.preliminary x)=W.site x
  pairEnds:∀x u o,endSigned (W.site x) (W.pair x u o)=W.site u
  reversePair:J≃J
  reversePaths:∀x u o,W.pair u x (reversePair o)=reverseGaugeRoute (W.pair x u o)
  selfPaths:∀x o,W.pair x x o=[]
  weightReverse:∀o,W.weight (reversePair o)=W.weight o
  weightNonneg:∀o,0≤W.weight o
  weightNormalized:∑o,W.weight o=1

def actualOrderedFrameRouteCertificate (root:Site n)(lift:I→LiftVector)(σ:FrameOrder):
    ActualFrameRouteCertificate (actualOrderedFrameTable root lift σ) where
  preliminaryEnds x:=actualOrderedRouteEndpoint root σ (lift x)
  pairEnds x u o:=actualOrderedRelativeEndpoint root o (lift x) (lift u)
  reversePair:=
    { toFun:=actualReverseOrder
      invFun:=actualReverseOrder
      left_inv:=by
        intro p; ext i; fin_cases i <;> simp [actualReverseOrder]
      right_inv:=by
        intro p; ext i; fin_cases i <;> simp [actualReverseOrder] }
  reversePaths x u o:=by
    change actualOrderedLiftRoute (actualReverseOrder o) (lift x-lift u)=
      reverseGaugeRoute (actualOrderedLiftRoute o (lift u-lift x))
    rw [actualOrderedRouteReverse]
    congr 1
    abel
  selfPaths x o:=by
    change actualOrderedLiftRoute o (lift x-lift x)=[]
    rw [sub_self,actualOrderedRouteSelf]
  weightReverse _:=rfl
  weightNonneg _:=by norm_num [actualOrderedFrameTable]
  weightNormalized:=by norm_num [actualOrderedFrameTable,Fintype.card_perm]


end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOrderedFrameRouteCertificate

/-! Exact retained source body ActualFirstClosedSameLiftRootedBond432 from first-hard-tree-native -/

/-! Exact original physical closed cochain on the native torus:
same integer COVER lift implies equal signed integral, including
harmonic periods; never infer equality from modular endpoint alone.
The literal protected rootedBond on flat closed input equals its
true straight root-to-root connector, no fitted Q1 or chosen global φ. -/
namespace Step17Source.Occupied.HardTwo
open Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualNativeAdditiveAxialCurl851
  XuGap.ActualNativePathEdit948
open scoped BigOperators
noncomputable section
local instance : BEq Step := instBEqOfDecidableEq
variable {n:ℕ}[NeZero n]

theorem actualFirstClosedSameLift432 (A:Cochain n)(hCurl:∀x i j,curl A x i j=0)
    (x:Site n)(p q:List Step)(hLift:SameLift p q):
    sumSigned A x p=sumSigned A x q:=by
  have h:ActualLocalPrefixSquareCap432 A x (p.length+2*q.length) 0:=by
    intro a _ s t
    rw [actualLinearSignedSquare_absCurl432,hCurl,abs_zero]
  have hp:=actualLinearSameLiftLocal432 A x p q hLift 0 (le_refl _) h
  rw [mul_zero,abs_nonpos_iff] at hp
  exact sub_eq_zero.mp hp

variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]

def actualFirstClosedRootRead432(A:Cochain n)(root:Site n)(lift:I→LiftVector)(x:I):ℝ:=
  sumSigned A root (canonicalRoute (lift x))

theorem actualFirstClosedPairRootRead432 (A:Cochain n)(hCurl:∀x i j,curl A x i j=0)
    (root:Site n)(lift:I→LiftVector)(σ o:FrameOrder)(x u:I):
    sumSigned A ((actualOrderedFrameTable root lift σ).site x) ((actualOrderedFrameTable root lift σ).pair x u o)=
      actualFirstClosedRootRead432 A root lift u-actualFirstClosedRootRead432 A root lift x:=by
  let p:=canonicalRoute (lift x)
  let q:=actualOrderedLiftRoute o (lift u-lift x)
  have hl:SameLift (p++q) (canonicalRoute (lift u)):=by
    intro i
    have he:signedNet (p++q) i=signedNet (canonicalRoute (lift u)) i:=by
      rw [signedNet_append,show signedNet p i=lift x i from canonicalRoute_net _ _,
        show signedNet q i=(lift u-lift x) i from actualOrderedLiftNet _ _ _,
        canonicalRoute_net]
      simp [Pi.sub_apply]
    unfold signedNet at he
    omega
  have he:=actualFirstClosedSameLift432 A hCurl root (p++q) (canonicalRoute (lift u)) hl
  rw [sumSigned_append] at he
  change sumSigned A (endSigned root p) q=sumSigned A root (canonicalRoute (lift u))-sumSigned A root p
  linarith

theorem actualFirstClosedFrameRootRead432(A:Cochain n)(hCurl:∀x i j,curl A x i j=0)
    (root:Site n)(lift:I→LiftVector)(σ:FrameOrder)(x r0:I)(hroot:lift r0=0):
    frameResponse (actualOrderedFrameTable root lift σ).site (actualOrderedFrameTable root lift σ).pair
      (actualOrderedFrameTable root lift σ).weight A x-
      frameResponse (actualOrderedFrameTable root lift σ).site (actualOrderedFrameTable root lift σ).pair
      (actualOrderedFrameTable root lift σ).weight A r0=
    actualFirstClosedRootRead432 A root lift x:=by
  let W:=actualOrderedFrameTable root lift σ
  let C:=actualOrderedFrameRouteCertificate root lift σ
  have h(x:I):frameResponse W.site W.pair W.weight A x=
      actualFirstClosedRootRead432 A root lift x -
      (∑u:I,actualFirstClosedRootRead432 A root lift u)/(Fintype.card I:ℝ):=by
    unfold frameResponse
    simp_rw [show ∀u o,sumSigned A (W.site x) (W.pair x u o)=
      actualFirstClosedRootRead432 A root lift u-actualFirstClosedRootRead432 A root lift x from
        fun u o=>actualFirstClosedPairRootRead432 A hCurl root lift σ o x u]
    have hw(u:I):(∑o:FrameOrder,W.weight o*(actualFirstClosedRootRead432 A root lift u-
        actualFirstClosedRootRead432 A root lift x))=
        actualFirstClosedRootRead432 A root lift u-actualFirstClosedRootRead432 A root lift x:=by
      rw [←Finset.sum_mul,show (∑o:FrameOrder,W.weight o)=1 from C.weightNormalized,one_mul]
    simp_rw [hw]
    rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    have hc:(Fintype.card I:ℝ)≠0:=by exact_mod_cast Fintype.card_ne_zero
    field_simp [hc] <;> ring
  change frameResponse W.site W.pair W.weight A x-frameResponse W.site W.pair W.weight A r0=_
  rw [h,h]
  have hr:actualFirstClosedRootRead432 A root lift r0=0:=by
    simp [actualFirstClosedRootRead432,hroot,canonicalRoute,axisRoute,sumSigned]
  rw [hr]
  ring

variable {N:ℕ+}{L J:ℕ}
local instance : NeZero N.val:=⟨N.ne_zero⟩

theorem actualFirstClosedProtectedRootedBond432(hL:0<L)
    (D:ActualFirstProtectedBondRecord432 N (I:=I) L J)(A:Cochain N.val)
    (hCurl:∀x i j,curl A x i j=0):
    actualFirstRecordRootedBondLinear432 D A=sumSigned A D.rootL (List.replicate L (.inl D.axis)):=by
  let WL:=actualOrderedFrameTable D.rootL D.lift D.σL
  let WR:=actualOrderedFrameTable D.rootR D.lift D.σR
  let r:List Step:=List.replicate L (.inl D.axis)
  have hterm(q:ActualFirstVariableOffsetChoice L J):
      (frameResponse WL.site WL.pair WL.weight A (D.member q)-
        frameResponse WL.site WL.pair WL.weight A D.r0)+
      sumSigned A (WL.site (D.member q)) r-
      (frameResponse WR.site WR.pair WR.weight A (D.member q)-
        frameResponse WR.site WR.pair WR.weight A D.r0)=sumSigned A D.rootL r:=by
    rw [actualFirstClosedFrameRootRead432 A hCurl D.rootL D.lift D.σL _ _ D.rootLift,
      actualFirstClosedFrameRootRead432 A hCurl D.rootR D.lift D.σR _ _ D.rootLift]
    let p:=canonicalRoute (D.lift (D.member q))
    have hl:SameLift (p++r) (r++p):=by
      intro i
      have h:signedNet (p++r) i=signedNet (r++p) i:=by rw [signedNet_append,signedNet_append,add_comm]
      unfold signedNet at h
      omega
    have he:=actualFirstClosedSameLift432 A hCurl D.rootL (p++r) (r++p) hl
    rw [sumSigned_append,sumSigned_append] at he
    have hr:endSigned D.rootL r=D.rootR:=D.rootSpacing
    rw [hr] at he
    change sumSigned A D.rootL p+sumSigned A (endSigned D.rootL p) r-
      sumSigned A D.rootR p=sumSigned A D.rootL r
    linarith
  change (∑q:ActualFirstVariableOffsetChoice L J,(1/(L:ℝ)^(4*J))*
      ((frameResponse WL.site WL.pair WL.weight A (D.member q)-
        frameResponse WL.site WL.pair WL.weight A D.r0)+
      sumSigned A (WL.site (D.member q)) r-
      (frameResponse WR.site WR.pair WR.weight A (D.member q)-
        frameResponse WR.site WR.pair WR.weight A D.r0)))=_
  simp_rw [hterm]
  rw [←Finset.sum_mul,actualFirstRecordOffsetWeight432 (J:=J) hL,one_mul]
end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualFirstClosedProtectedRootedBond432

/-! Exact retained source body ActualFirstNativeHardLiftedFlat432 from first-hard-tree-native -/

/-! Actual one-grid MID cochain obtained from same raw doubled hard
two-link read at true odd roots. A signed MID step is two identical
raw signed steps; negative uses true predecessor twice. Thus actual
closed raw cochain gives closed MID and true protected Q1 straight
length 2L on the hard fine lattice, without independent MID fit. -/
namespace Step17Source.Occupied.HardTwo
open Step17Source.Occupied.Marked Step17Source.Occupied.Reindex
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeAdditiveAxialCurl851 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualNativePathEdit948
open scoped BigOperators
noncomputable section
local instance : BEq Step := instBEqOfDecidableEq
variable (N:ℕ+)(cutF:Paper.Lattice (N*2))(cutN:Paper.Lattice N)
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero (N*2).val:=⟨(N*2).ne_zero⟩

def actualFirstNativeHardRoot432(x:Site N.val):Site (N*2).val:=
  (siteEquiv (N*2) cutF).symm (Paper.fineSite (siteEquiv N cutN x))

def actualFirstNativeHardMidScalar432(A:Cochain (N*2).val):Cochain N.val:=
  fun e=>A (actualFirstNativeHardRoot432 N cutF cutN e.1,e.2)+
    A (advance (actualFirstNativeHardRoot432 N cutF cutN e.1) e.2,e.2)

theorem actualFirstNativeHardRootAdvance432(x:Site N.val)(i:Fin 4):
    actualFirstNativeHardRoot432 N cutF cutN (advance x i)=
      advance (advance (actualFirstNativeHardRoot432 N cutF cutN x) i) i:=
  actualFirstNativeHardRootStepTwice432 N cutF cutN x i

theorem actualFirstNativeHardRootRetreat432(x:Site N.val)(i:Fin 4):
    actualFirstNativeHardRoot432 N cutF cutN (retreat x i)=
      retreat (retreat (actualFirstNativeHardRoot432 N cutF cutN x) i) i:=by
  have he:=actualFirstNativeHardRootAdvance432 N cutF cutN (retreat x i) i
  rw [advance_retreat] at he
  have ht:=congrArg (fun y=>retreat (retreat y i) i) he
  simpa [retreat_advance] using ht.symm

theorem actualFirstNativeHardRootSignedStep432(x:Site N.val)(s:Step):
    actualFirstNativeHardRoot432 N cutF cutN (stepEnd x s)=
      endSigned (actualFirstNativeHardRoot432 N cutF cutN x) [s,s]:=by
  cases s with
  | inl i=>exact actualFirstNativeHardRootAdvance432 N cutF cutN x i
  | inr i=>exact actualFirstNativeHardRootRetreat432 N cutF cutN x i

theorem actualFirstNativeHardMidSignedStepRead432(A:Cochain (N*2).val)(x:Site N.val)(s:Step):
    stepVal (actualFirstNativeHardMidScalar432 N cutF cutN A) x s=
      sumSigned A (actualFirstNativeHardRoot432 N cutF cutN x) [s,s]:=by
  cases s with
  | inl i=>simp [stepVal,stepEnd,sumSigned,actualFirstNativeHardMidScalar432]
  | inr i=>
    simp [stepVal,stepEnd,sumSigned,actualFirstNativeHardMidScalar432,
      actualFirstNativeHardRootRetreat432,advance_retreat] <;> ring

def actualFirstHardExpandPath432(p:List Step):List Step:=p.flatMap (fun s=>[s,s])

theorem actualFirstHardExpandSignedEnd432(x:Site N.val)(p:List Step):
    endSigned (actualFirstNativeHardRoot432 N cutF cutN x) (actualFirstHardExpandPath432 p)=
      actualFirstNativeHardRoot432 N cutF cutN (endSigned x p):=by
  induction p generalizing x with
  | nil=>rfl
  | cons s p ih=>
    change endSigned (actualFirstNativeHardRoot432 N cutF cutN x) ([s,s]++actualFirstHardExpandPath432 p)=
      actualFirstNativeHardRoot432 N cutF cutN (endSigned (stepEnd x s) p)
    rw [endSigned_append,←actualFirstNativeHardRootSignedStep432,ih]

theorem actualFirstHardExpandSignedRead432(A:Cochain (N*2).val)(x:Site N.val)(p:List Step):
    sumSigned (actualFirstNativeHardMidScalar432 N cutF cutN A) x p=
      sumSigned A (actualFirstNativeHardRoot432 N cutF cutN x) (actualFirstHardExpandPath432 p):=by
  induction p generalizing x with
  | nil=>rfl
  | cons s p ih=>
    change stepVal (actualFirstNativeHardMidScalar432 N cutF cutN A) x s+
      sumSigned (actualFirstNativeHardMidScalar432 N cutF cutN A) (stepEnd x s) p=
      sumSigned A (actualFirstNativeHardRoot432 N cutF cutN x) ([s,s]++actualFirstHardExpandPath432 p)
    rw [sumSigned_append,actualFirstNativeHardMidSignedStepRead432,ih,actualFirstNativeHardRootSignedStep432]

theorem actualFirstNativeHardClosedMID432(A:Cochain (N*2).val)
    (hCurl:∀x i j,curl A x i j=0):
    ∀x i j,curl (actualFirstNativeHardMidScalar432 N cutF cutN A) x i j=0:=by
  intro x i j
  let R:=actualFirstNativeHardRoot432 N cutF cutN x
  let B:=actualFirstNativeHardMidScalar432 N cutF cutN A
  have hl:SameLift ([.inl i,.inl i,.inl j,.inl j]:List Step)
      [.inl j,.inl j,.inl i,.inl i]:=by
    intro k; simp [List.count_cons] <;> omega
  have he:=actualFirstClosedSameLift432 A hCurl R _ _ hl
  have h1:=actualFirstHardExpandSignedRead432 N cutF cutN A x [.inl i,.inl j]
  have h2:=actualFirstHardExpandSignedRead432 N cutF cutN A x [.inl j,.inl i]
  change sumSigned B x [.inl i,.inl j]=sumSigned A R [.inl i,.inl i,.inl j,.inl j] at h1
  change sumSigned B x [.inl j,.inl i]=sumSigned A R [.inl j,.inl j,.inl i,.inl i] at h2
  rw [←h1,←h2] at he
  change curl B x i j=0
  simp [sumSigned,stepEnd,stepVal] at he
  unfold curl
  linarith

theorem actualFirstHardExpandStraight432(i:Fin 4)(L:ℕ):
    actualFirstHardExpandPath432 (List.replicate L (.inl i))=
      List.replicate (2*L) (.inl i):=by
  induction L with
  | zero=>rfl
  | succ L ih=>
    rw [List.replicate_succ]
    change (Sum.inl i)::(Sum.inl i)::actualFirstHardExpandPath432 (List.replicate L (.inl i))=_
    rw [ih,show 2*(L+1)=2*L+1+1 by omega,List.replicate_succ,List.replicate_succ]

variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]{L J:ℕ}
theorem actualFirstNativeHardClosedProtectedStraight432(hL:0<L)
    (D:ActualFirstProtectedBondRecord432 N (I:=I) L J)(A:Cochain (N*2).val)
    (hCurl:∀x i j,curl A x i j=0):
    actualFirstRecordRootedBondLinear432 D (actualFirstNativeHardMidScalar432 N cutF cutN A)=
      sumSigned A (actualFirstNativeHardRoot432 N cutF cutN D.rootL) (List.replicate (2*L) (.inl D.axis)):=by
  rw [actualFirstClosedProtectedRootedBond432 hL D _
    (actualFirstNativeHardClosedMID432 N cutF cutN A hCurl),
    actualFirstHardExpandSignedRead432,actualFirstHardExpandStraight432]

end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualFirstNativeHardClosedProtectedStraight432

/-! Exact retained source body ActualFirstNativeHardLiftReadRoster432 from first-hard-tree-native -/

/-! Actual raw doubled hard stored read roster of an actual signed
MID word. Each actual positive MID stored link has its genuine two
raw halves in the doubled signed physical path, including reverse
order for negative steps. No shortest path substitution or dropped
occurrence. -/
namespace Step17Source.Occupied.HardTwo
open Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeGroupedPathPrice851
open scoped BigOperators
noncomputable section
variable (N:ℕ+)(cutF:Paper.Lattice (N*2))(cutN:Paper.Lattice N)
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero (N*2).val:=⟨(N*2).ne_zero⟩

theorem actualFirstHardExpandLength432(p:List Step):
    (actualFirstHardExpandPath432 p).length=2*p.length:=by
  induction p with
  | nil=>rfl
  | cons s p ih=>
    change ([s,s]++actualFirstHardExpandPath432 p).length=2*(p.length+1)
    rw [List.length_append,ih]
    simp
    omega

theorem actualFirstHardExpandAppend432(p q:List Step):
    actualFirstHardExpandPath432 (p++q)=actualFirstHardExpandPath432 p++actualFirstHardExpandPath432 q:=by
  simp [actualFirstHardExpandPath432,List.flatMap_append]

theorem actualFirstNativeHardExpandedReadMem432
    (x:Site N.val)(p:List Step)(e:Link N.val)(he:e∈actualRouteReads x p):
    (actualFirstNativeHardRoot432 N cutF cutN e.1,e.2)∈
      actualRouteReads (actualFirstNativeHardRoot432 N cutF cutN x) (actualFirstHardExpandPath432 p) ∧
    (advance (actualFirstNativeHardRoot432 N cutF cutN e.1) e.2,e.2)∈
      actualRouteReads (actualFirstNativeHardRoot432 N cutF cutN x) (actualFirstHardExpandPath432 p):=by
  induction p generalizing x with
  | nil=>simp [actualRouteReads] at he
  | cons s p ih=>
    simp only [actualRouteReads,List.mem_cons] at he
    change _∈actualRouteReads (actualFirstNativeHardRoot432 N cutF cutN x) ([s,s]++actualFirstHardExpandPath432 p) ∧
      _∈actualRouteReads (actualFirstNativeHardRoot432 N cutF cutN x) ([s,s]++actualFirstHardExpandPath432 p)
    rw [routeReads_append,←actualFirstNativeHardRootSignedStep432]
    rcases he with he|he
    · subst e
      cases s with
      | inl i=>
        simp only [actualRouteReads,stepStoredLink,stepEnd]
        exact ⟨List.mem_append.mpr (Or.inl (List.Mem.head _)),
          List.mem_append.mpr (Or.inl (List.Mem.tail _ (List.Mem.head _)))⟩
      | inr i=>
        simp only [actualRouteReads,stepStoredLink,stepEnd,actualFirstNativeHardRootRetreat432,advance_retreat]
        exact ⟨List.mem_append.mpr (Or.inl (List.Mem.tail _ (List.Mem.head _))),
          List.mem_append.mpr (Or.inl (List.Mem.head _))⟩
    · have h:=ih (stepEnd x s) he
      exact ⟨List.mem_append.mpr (Or.inr h.1),List.mem_append.mpr (Or.inr h.2)⟩

end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualFirstNativeHardExpandedReadMem432

/-! Exact retained source body ActualFirstNativeFlatStationaryRowsCore432 from first-hard-native-thin -/

/-! Literal native-coordinate expansion of original first full uncut
E1: once the positive raw hard Wilson curvature row, then the actual
384 signed soft-noise rows with sqrt κ/sqrt 384. Same actual shared
protected table per channel, hard two stored raw halves, and the actual
rooted predictor, never a fitted Q1. This is the algebraic signed
quadratic source; equality to the complete original C3/base stationary
action and same selected physical analytic read is a separate source. -/
namespace Step17Source.Occupied.HardTwo
open Step17Source.Occupied.Marked Step17Source.Occupied.Reindex
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeAdditiveAxialCurl851
open scoped BigOperators Matrix
noncomputable section
variable (N M:ℕ+)(L J:ℕ)(hL:0<L)(hNM:N.val=L*M.val)
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : NeZero (N*2).val:=⟨(N*2).ne_zero⟩
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]

abbrev ActualFirstNativePotential432(n:ℕ):=Link n×Fin 3→ℝ
abbrev ActualFirstNativeUncutRow432(N M:ℕ+):=
    (RegisteredFace (N*2).val×Fin 3)⊕(ActualFirstSignedChannel432×Link M.val×Fin 3)

def actualFirstNativeHardMidPotential432(cutF:Paper.Lattice (N*2))(cutN:Paper.Lattice N)
    (A:ActualFirstNativePotential432 (N*2).val):ActualFirstNativePotential432 N.val:=
  fun e=>
    let x:Site (N*2).val:=(siteEquiv (N*2) cutF).symm (Paper.fineSite (siteEquiv N cutN e.1.1))
    A ((x,e.1.2),e.2)+A ((advance x e.1.2,e.1.2),e.2)

def actualFirstNativeSignedHardPotential432(cutF:Paper.Lattice (N*2))(center:Paper.Lattice N)
    (h:ActualFirstSignedChannel432)(A:ActualFirstNativePotential432 (N*2).val):
    ActualFirstNativePotential432 (N*2).val:=
  fun e=>if h.2 e.1.2 then A (actualFirstSignedFineNativeStored432 N cutF center h e.1,e.2)
    else -A (actualFirstSignedFineNativeStored432 N cutF center h e.1,e.2)

def actualFirstNativeSignedCoarsePotential432(h:ActualFirstSignedChannel432)
    (B:ActualFirstNativePotential432 M.val):ActualFirstNativePotential432 M.val:=
  fun e=>if h.2 e.1.2 then B (actualOldNativeSignedPhysicalStored432 h e.1,e.2)
    else -B (actualOldNativeSignedPhysicalStored432 h e.1,e.2)

def actualFirstNativeSharedLinearQ1432
    (cutF:Paper.Lattice (N*2))(cutN:Paper.Lattice N)
    (S:ActualFirstSignedChannel432→ActualFirstSharedProtectedSiteTable432 N M L J (I:=I))
    (h:ActualFirstSignedChannel432)(A:ActualFirstNativePotential432 (N*2).val)
    (b:Link M.val)(col:Fin 3):ℝ:=
  let D:=actualFirstSharedSiteBondRecord432 N M L J (S h) hL hNM b
  let As:=actualFirstNativeSignedHardPotential432 N cutF (cutN+1) h A
  let Mid:=actualFirstNativeHardMidPotential432 N cutF cutN As
  actualFirstRecordRootedBondLinear432 D (fun e=>Mid (e,col))

def actualFirstNativeUncutE1432
    (cutF:Paper.Lattice (N*2))(cutN:Paper.Lattice N)
    (S:ActualFirstSignedChannel432→ActualFirstSharedProtectedSiteTable432 N M L J (I:=I))
    (κ:ℝ)(A:ActualFirstNativePotential432 (N*2).val)(B:ActualFirstNativePotential432 M.val):
    ActualFirstNativeUncutRow432 N M→ℝ
  | .inl p=>curl (fun e=>A (e,p.2)) p.1.1 (orderedFaceAxis p.1.2 0) (orderedFaceAxis p.1.2 1)
  | .inr p=>
     (1/Real.sqrt 384)*Real.sqrt κ*
       (actualFirstNativeSignedCoarsePotential432 M p.1 B p.2-
         actualFirstNativeSharedLinearQ1432 N M L J hL hNM cutF cutN S p.1 A p.2.1 p.2.2)

def actualFirstNativeUncutS2432
    (cutF:Paper.Lattice (N*2))(cutN:Paper.Lattice N)
    (S:ActualFirstSignedChannel432→ActualFirstSharedProtectedSiteTable432 N M L J (I:=I))
    (κ:ℝ)(A:ActualFirstNativePotential432 (N*2).val)(B:ActualFirstNativePotential432 M.val):ℝ:=
  (1/2:ℝ)*∑i,(actualFirstNativeUncutE1432 N M L J hL hNM cutF cutN S κ A B i)^2

end
end Step17Source.Occupied.HardTwo
