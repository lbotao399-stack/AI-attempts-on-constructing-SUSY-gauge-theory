import ActualFirstLocalSameLiftLinearGap432
import ActualProtectedRecordRootedLinearCore432
import ActualOldOrderedFrameRouteCertificate432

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
