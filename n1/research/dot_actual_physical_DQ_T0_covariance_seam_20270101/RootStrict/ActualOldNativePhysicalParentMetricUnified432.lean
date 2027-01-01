import ActualOldCenteredOffsetBoundsUnified432
import ActualOldNativeCanonicalHeldCovariance432
import ActualOldNativeInverseShellUnified432

/-! Original OLD single-grid physical parent distance and genuine
centered raw residue. Metric uses the actual native parent, raw
stored start and actual axis/color, with no hard-two multiplicity. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualNativeFaceSelectorBall851 XuGap.ActualNativeInverseShell851
  XuGap.ActualReplicaPlaquette851
open scoped BigOperators
noncomputable section
variable (N M:ℕ+)(L:ℕ)
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
local notation "Col"=>ActualOldOrdinaryNativeCol432 N

def actualOldNativeColumnDist432(i j:Col):ℝ:=
  dist (nativeCenteredParent (m:=M.val) L i.1.1)
    (nativeCenteredParent (m:=M.val) L j.1.1)

/-- Actual centered raw coordinates in the original physical cell,
obtained from the true native root-offset identity. -/
theorem actualOldNativeRawCoord432(hL:0<L)(hNM:N.val=L*M.val)
    (x:XuGap.ActualFiniteSU2OverlapU01.Site N.val)(a:Fin 4):
    toNativeSite x a=(((L:ℤ)*((nativeCenteredParent (m:=M.val) L x a).val:ℤ))+
      actualOldNativeCenteredOffset432 L x a:ℤ):=by
  have h:=actualOldNativeRootOffset432 L hL hNM x a
  unfold actualOldNativeCenteredRoot432 actualOldNativeCoord432 at h
  rw [XuGap.ActualRepairCompatiblePair851.fineCenterCoord,actualOldNativeParentCoord432,
    ←nativeCenteredParentVal (m:=M.val) L x a] at h
  simpa [toNativeSite,Int.cast_add,Int.cast_mul] using h.symm

/-- A true parent-to-parent displacement lift gives an exact physical
raw relative integer lift. The centered offset difference is <L. -/
theorem actualOldNativeRawParentLift432(hL:0<L)(hNM:N.val=L*M.val)
    (x y:XuGap.ActualFiniteSU2OverlapU01.Site N.val)(z:Fin 4→ℤ)
    (hz:torusShift (nativeCenteredParent (m:=M.val) L x) z=
      nativeCenteredParent (m:=M.val) L y):
    torusShift (toNativeSite x)
      (fun a=>(L:ℤ)*z a+actualOldNativeCenteredOffset432 L y a-
        actualOldNativeCenteredOffset432 L x a)=toNativeSite y:=by
  funext a
  let p:=nativeCenteredParent (m:=M.val) L x
  let q:=nativeCenteredParent (m:=M.val) L y
  have hpq:=congrFun hz a
  change p a+(z a:ZMod M.val)=q a at hpq
  have hqInt:(((q a).val:ℤ):ZMod M.val)=
      ((((p a).val:ℤ)+z a:ℤ):ZMod M.val):=by
    simpa [Int.cast_add,ZMod.natCast_zmod_val] using hpq.symm
  obtain ⟨k,hk⟩:=(ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp hqInt
  have hN:(N.val:ℤ)=(L:ℤ)*(M.val:ℤ):=by exact_mod_cast hNM
  have hdiv:(N.val:ℤ)∣(L:ℤ)*((q a).val:ℤ)-((L:ℤ)*((p a).val:ℤ)+(L:ℤ)*z a):=by
    refine ⟨-k,?_⟩
    rw [hN]
    linear_combination -(L:ℤ)*hk
  have he:(((L:ℤ)*((p a).val:ℤ)+(L:ℤ)*z a:ℤ):ZMod N.val)=
      ((L:ℤ)*((q a).val:ℤ):ℤ):=
    (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mpr hdiv
  change toNativeSite x a+((L:ℤ)*z a+actualOldNativeCenteredOffset432 L y a-
    actualOldNativeCenteredOffset432 L x a:ℤ)=toNativeSite y a
  rw [actualOldNativeRawCoord432 N M L hL hNM x a,actualOldNativeRawCoord432 N M L hL hNM y a]
  push_cast at he ⊢
  dsimp [p,q] at he
  linear_combination he

theorem actualOldNativeRawParentMetric432(hL:0<L)(hNM:N.val=L*M.val)(i j:Col):
    (nativeSupDist (toNativeSite i.1.1) (toNativeSite j.1.1):ℝ)≤
      (L:ℝ)*actualOldNativeColumnDist432 N M L i j+(L:ℝ):=by
  classical
  let x:=i.1.1
  let y:=j.1.1
  let p:=nativeCenteredParent (m:=M.val) L x
  let q:=nativeCenteredParent (m:=M.val) L y
  let D:=nativeSupDist p q
  obtain ⟨z,hz,hzbound⟩:=nativeSupSpec p q
  let v:=fun a=>(L:ℤ)*z a+actualOldNativeCenteredOffset432 L y a-actualOldNativeCenteredOffset432 L x a
  have hlen:∀a,|v a|≤(L*(D+1):ℕ):=by
    intro a
    have hx:=actualOldOffsetCenteredBounds432 L hL x a
    have hy:=actualOldOffsetCenteredBounds432 L hL y a
    have hz':=abs_le.mp (hzbound a)
    unfold v
    apply abs_le.mpr
    push_cast
    constructor <;> nlinarith
  have hm:nativeSupDist (toNativeSite x) (toNativeSite y)≤L*(D+1):=
    Nat.find_min' _ ⟨v,actualOldNativeRawParentLift432 N M L hL hNM x y z hz,hlen⟩
  change (nativeSupDist (toNativeSite x) (toNativeSite y):ℝ)≤(L:ℝ)*(D:ℝ)+(L:ℝ)
  have hh:(nativeSupDist (toNativeSite x) (toNativeSite y):ℝ)≤(L:ℝ)*((D:ℝ)+1):=by exact_mod_cast hm
  linarith

def actualOldNativeColumnOrient432(q:Col):Fin 4×Fin 4:=
  (q.1.2,Fin.castLE (by decide:3≤4) q.2)

theorem actualOldNativeColumnAnchorOrientInjective432:
    Function.Injective (fun q:Col=>(toNativeSite q.1.1,actualOldNativeColumnOrient432 N q)):=by
  intro i j h
  rcases i with ⟨⟨x,a⟩,c⟩
  rcases j with ⟨⟨y,b⟩,d⟩
  simp only [actualOldNativeColumnOrient432,Prod.mk.injEq] at h
  obtain ⟨hx,rfl,hc⟩:=h
  have hxy:x=y:=by
    apply siteCoordInjective
    intro k
    exact congrFun hx k
  subst y
  have hcd:c=d:=Fin.ext (congrArg (fun x : Fin 4 => x.val) hc)
  subst d
  rfl

theorem actualOldNativeColumnShell432(hL:0<L)(hNM:N.val=L*M.val)(a:ℝ)(ha:0<a)(i:Col):
    ∑j:Col,Real.exp (-a*actualOldNativeColumnDist432 N M L i j)≤
      Real.exp (a*(L:ℝ)/(L:ℝ))*nativeShellConstant (a/(L:ℝ)):=
  actualNativeMetricShell (fun q:Col=>toNativeSite q.1.1) (actualOldNativeColumnOrient432 N)
    (actualOldNativeColumnAnchorOrientInjective432 N) (actualOldNativeColumnDist432 N M L)
    a (L:ℝ) (L:ℝ) ha (by exact_mod_cast hL)
    (actualOldNativeRawParentMetric432 N M L hL hNM) i

end
end Step17Source.Occupied.Marked
