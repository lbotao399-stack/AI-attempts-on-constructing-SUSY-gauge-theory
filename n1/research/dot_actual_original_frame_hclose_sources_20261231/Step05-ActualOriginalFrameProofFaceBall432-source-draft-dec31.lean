import Step05ActualOriginalLocalSameLiftFrameGuard432
import Step05ActualOriginalPhysicalBoundaryMesh432

/-! Exact metric registration of ONLY proof-only filling face origins
in the actual finite same-lift pure-swap program. The original weak
plaquette guard must cover this true local native ball. These are not
added to numerical path read lists or held-owner rosters. -/
noncomputable section
namespace XuGap.ActualNativePathEdit948
open ActualNativeSignedRootedPredictor851 ActualNativeSignedPathStokes948
  ActualLocalRepairPathFit851 ActualFiniteSU2OverlapU01
  ActualGeneratedSeedGeometry851 ActualRepairRectCuts432
  ActualNativeFaceSelectorBall851
variable {n:ℕ}[NeZero n]

def actualStepLiftVector432:Step→Index
  | .inl j=>actualAxisUnit432 j
  | .inr j=>-actualAxisUnit432 j

def actualPathLiftVector432:List Step→Index
  | []=>0
  | s::p=>actualStepLiftVector432 s+actualPathLiftVector432 p

theorem actualStepLiftAbs432(s:Step)(j:Fin 4):
    |actualStepLiftVector432 s j|≤1:=by
  cases s <;> simp [actualStepLiftVector432,actualAxisUnit432]

theorem actualPathLiftAbs432(p:List Step)(j:Fin 4):
    |actualPathLiftVector432 p j|≤(p.length:ℤ):=by
  induction p with
  | nil=>simp [actualPathLiftVector432]
  | cons s p ih=>
    simp only [actualPathLiftVector432,Pi.add_apply,List.length_cons,Nat.cast_add,Nat.cast_one]
    exact (abs_add_le _ _).trans (by linarith [actualStepLiftAbs432 s j,ih])

theorem actualPhysicalMeshRetreat432(x:Index)(j:Fin 4):
    actualPhysicalMeshSite432 (n:=n) (x-actualAxisUnit432 j)=
      retreat (actualPhysicalMeshSite432 (n:=n) x) j:=by
  have h:=actualPhysicalMeshAdvance432 (n:=n) (x-actualAxisUnit432 j) j
  rw [sub_add_cancel] at h
  have hh:=congrArg (fun p=>retreat p j) h
  simpa only [retreat_advance] using hh.symm

theorem actualPhysicalMeshSignedStep432(x:Index)(s:Step):
    actualPhysicalMeshSite432 (n:=n) (x+actualStepLiftVector432 s)=
      stepEnd (actualPhysicalMeshSite432 (n:=n) x) s:=by
  cases s with
  | inl j=>exact actualPhysicalMeshAdvance432 _ _
  | inr j=>simpa [actualStepLiftVector432,sub_eq_add_neg] using actualPhysicalMeshRetreat432 x j

theorem actualPhysicalMeshSignedPath432(x:Index)(p:List Step):
    actualPhysicalMeshSite432 (n:=n) (x+actualPathLiftVector432 p)=
      endSigned (actualPhysicalMeshSite432 (n:=n) x) p:=by
  induction p generalizing x with
  | nil=>simp [actualPathLiftVector432,endSigned]
  | cons s p ih=>
    simp only [actualPathLiftVector432,endSigned,←add_assoc]
    rw [ih,actualPhysicalMeshSignedStep432]

theorem actualPhysicalSiteCanonicalLift432(x:ActualFiniteSU2OverlapU01.Site n):
    actualPhysicalMeshSite432 (n:=n) (actualSiteLift432 (toNativeSite x))=x:=by
  apply ActualReplicaPlaquette851.siteCoordInjective
  intro j
  unfold actualPhysicalMeshSite432
  rw [ActualReplicaPlaquette851.fromNativeSiteCoord]
  change ((actualSiteLift432 (toNativeSite x) j:ℤ):ZMod n)=_
  simpa [toNativeSite] using congrFun (actualSiteLiftProjection432 (toNativeSite x)) j

theorem actualSignedEndNativeDisplacement432(root:ActualFiniteSU2OverlapU01.Site n)(p:List Step):
    torusShift (toNativeSite root) (actualPathLiftVector432 p)=toNativeSite (endSigned root p):=by
  let x:=actualSiteLift432 (toNativeSite root)
  have hroot:=actualPhysicalSiteCanonicalLift432 root
  have h:=congrArg toNativeSite (actualPhysicalMeshSignedPath432 (n:=n) x p)
  rw [hroot,actualPhysicalMeshSiteNative432] at h
  rw [←h]
  funext j
  change toNativeSite root j+(actualPathLiftVector432 p j:ZMod n)=
    ((x+actualPathLiftVector432 p) j:ZMod n)
  rw [Pi.add_apply,Int.cast_add]
  congr 1
  exact (congrFun (actualSiteLiftProjection432 (toNativeSite root)) j).symm

theorem actualSignedEndInNativeBall432(root:ActualFiniteSU2OverlapU01.Site n)
    (p:List Step)(m:ℕ)(hp:p.length≤m):
    toNativeSite (endSigned root p)∈actualSiteBall m (toNativeSite root):=by
  rw [←actualSignedEndNativeDisplacement432]
  apply shiftInBall
  intro j
  exact (actualPathLiftAbs432 p j).trans (by exact_mod_cast hp)

/-- Lower positive face origin is the actual prefix followed by at
most two negative displacements. For a genuine swap this count
does not exceed the source padded word length. -/
def actualNegativeStep432:Step→List Step
  | .inl _=>[]
  | .inr j=>[.inr j]

theorem actualNegativeStepLength432(s:Step):(actualNegativeStep432 s).length≤1:=by
  cases s <;> simp [actualNegativeStep432]

theorem actualFaceOriginPrefix432(root:ActualFiniteSU2OverlapU01.Site n)
    (a:List Step)(s t:Step):
    (squareLabel (endSigned root a) s t).1=
      endSigned root (a++actualNegativeStep432 s++actualNegativeStep432 t):=by
  rcases s with j|j <;> rcases t with i|i <;>
    simp [squareLabel,actualNegativeStep432,endSigned_append,endSigned]

theorem actualEditFaceBall432(root:ActualFiniteSU2OverlapU01.Site n)
    {p q:List Step}(e:Edit p q)(he:actualEditSwapOnly432 e)
    (f:FaceLabel n)(hf:f∈editFaces root e):
    toNativeSite f.1∈actualSiteBall p.length (toNativeSite root):=by
  cases e with
  | cancel=>exact False.elim he
  | insert=>exact False.elim he
  | swap a b s t=>
    simp only [editFaces,List.mem_singleton] at hf
    subst f
    rw [actualFaceOriginPrefix432]
    apply actualSignedEndInNativeBall432
    simp only [List.length_append,List.length_cons]
    have hS:=actualNegativeStepLength432 s
    have hT:=actualNegativeStepLength432 t
    omega

theorem actualChainFaceBall432(root:ActualFiniteSU2OverlapU01.Site n)
    {p q:List Step}(t:Chain p q)(ht:actualChainSwapOnly432 t)
    (f:FaceLabel n)(hf:f∈chainFaces root t):
    toNativeSite f.1∈actualSiteBall p.length (toNativeSite root):=by
  induction t with
  | nil=>simp [chainFaces] at hf
  | @cons p q r e t ih=>
    have he:actualEditSwapOnly432 e:=ht.1
    have hlen:p.length=q.length:=by
      cases e <;> simp [actualEditSwapOnly432] at he ⊢
    simp only [chainFaces] at hf
    rcases List.mem_append.mp hf with h0|h1
    · exact actualEditFaceBall432 root e he f h0
    · rw [hlen]
      exact ih ht.2 h1

/-- Membership in a true larger physical MID plaquette window. Its
weak cap directly supplies localChainPrice; no assumed hPath closure.
The source still must register that this physical ball belongs to its
actual selected complete guard stencil. -/
theorem actualSameLiftFaceBall432(root:ActualFiniteSU2OverlapU01.Site n)
    (p q:List Step)(h:SameLift p q)(f:FaceLabel n)
    (hf:f∈chainFaces root (actualLocalSameLiftProgram432 p q h)):
    toNativeSite f.1∈actualSiteBall (p.length+2*q.length) (toNativeSite root):=by
  have hh:=actualChainFaceBall432 root (actualLocalSameLiftProgram432 p q h)
    (actualLocalSameLiftProgramSwap432 p q h).1 f hf
  -- Use direct offset witnesses rather than an unproved local ball monotonicity.
  have hlen:(p++padding q).length≤p.length+2*q.length:=by
    simp only [List.length_append]
    exact Nat.add_le_add_left (padding_length q) _
  classical
  unfold actualSiteBall at hh
  obtain ⟨r,_,hr⟩:=Finset.mem_image.mp hh
  -- original offset witness bound (components lie in [-small,small]).
  have hb:∀j,|actualBoxOffset (p++padding q).length r j|≤((p++padding q).length:ℤ):=by
    intro j
    unfold actualBoxOffset
    have hh' := (r j).isLt
    apply abs_le.mpr
    constructor <;> omega
  rw [←hr]
  apply shiftInBall
  intro j
  exact (hb j).trans (by exact_mod_cast hlen)

end XuGap.ActualNativePathEdit948

namespace Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeSignedPathStokes948 XuGap.ActualNativePathEdit948
  XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualLocalRepairPathFit851
  XuGap.ActualNativeFaceSelectorBall851 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualNativeCurvatureChord851 XuGap.ActualU1GaugeAdmissionU01
variable {n:ℕ}[NeZero n]{I:Type}[Fintype I]

theorem actualSiteBallMono432 {b B:ℕ}(h:b≤B)
    (x y:XuGap.ActualNativeFaceSelectorBall851.Site n)
    (hy:y∈actualSiteBall b x):y∈actualSiteBall B x:=by
  classical
  unfold actualSiteBall at hy
  obtain ⟨r,_,hr⟩:=Finset.mem_image.mp hy
  rw [←hr]
  apply shiftInBall
  intro j
  have hb:|actualBoxOffset b r j|≤(b:ℤ):=by
    unfold actualBoxOffset
    have hj:=(r j).isLt
    apply abs_le.mpr
    constructor <;> omega
  exact hb.trans (by exact_mod_cast h)

/-- The actual original all-order guard consumes ORIGINAL local
weak MID face cap on the finite route-enclosing ball, not an
independently supplied path estimate. The ball radius is fixed
from actual path lengths before gauge sampling. -/
theorem actualOriginalFrameGuardFromWeakBall432(V:Config n)
    (root:ActualFiniteSU2OverlapU01.Site n)(lift:I→LiftVector)
    (B:ℕ)(τ δ:ℝ)(hτ:0≤τ)
    (hRoute:∀σ π x u,(actualFramePairFirstRoute432 lift σ π x u).length+
      2*(actualFramePairSecondRoute432 lift σ u).length≤B)
    (hWeak:∀f:FaceLabel n,toNativeSite f.1∈actualSiteBall B (toNativeSite root)→
      chord (plaquetteGroup V f.1 f.2.1 f.2.2)≤τ)
    (hδ:2*(B:ℝ)^2*τ<δ):
    actualAllOrderFrameGuard V root lift δ:=by
  apply actualFrameAllOrderGuardFromLocalFaces432 _ _ _ τ δ hτ
  · intro σ π x u f hf
    apply hWeak
    apply actualSiteBallMono432 (hRoute σ π x u)
    exact actualSameLiftFaceBall432 root _ _
      (actualFramePairSameLift432 lift σ π x u) f hf
  · intro σ π x u
    have hb:((((actualFramePairFirstRoute432 lift σ π x u).length+
      2*(actualFramePairSecondRoute432 lift σ u).length):ℕ):ℝ)≤B:=by
      exact_mod_cast hRoute σ π x u
    have hsq:((((actualFramePairFirstRoute432 lift σ π x u).length+
      2*(actualFramePairSecondRoute432 lift σ u).length):ℕ):ℝ)^2≤(B:ℝ)^2:=by
      apply pow_le_pow_left₀ (by positivity) hb
    exact (show 2*(((actualFramePairFirstRoute432 lift σ π x u).length+
      2*(actualFramePairSecondRoute432 lift σ u).length:ℕ):ℝ)^2*τ≤2*(B:ℝ)^2*τ
        from by nlinarith only [mul_le_mul_of_nonneg_right hsq hτ]).trans_lt hδ

/-- Fixed physical frame route lengths from actual ordered lifts.
The bound is a geometric property of the true original site table. -/
theorem actualOrderedLiftRouteLength432(σ:FrameOrder)(z:LiftVector):
    (actualOrderedLiftRoute σ z).length=∑i:Fin 4,(z i).natAbs:=by
  calc
    _=∑k:Fin 4,(z (σ k)).natAbs:=by
      simp [actualOrderedLiftRoute,axisRoute,Fin.sum_univ_four,Nat.add_assoc]
    _=_:=σ.sum_comp (fun i:Fin 4=>(z i).natAbs)

theorem actualLiftNatAbsSub432(a b:ℤ):(a-b).natAbs≤a.natAbs+b.natAbs:=by
  have hh:=abs_sub_le a 0 b
  rw [sub_zero,zero_sub,abs_neg] at hh
  exact_mod_cast hh

theorem actualFramePairRouteLength432(lift:I→LiftVector)(B:ℕ)
    (hB:∀x,∑i:Fin 4,(lift x i).natAbs≤B)(σ π:FrameOrder)(x u:I):
    (actualFramePairFirstRoute432 lift σ π x u).length+
      2*(actualFramePairSecondRoute432 lift σ u).length≤5*B:=by
  have hdiff:(∑i:Fin 4,(lift u i-lift x i).natAbs)≤2*B:=by
    calc
      _≤∑i:Fin 4,((lift u i).natAbs+(lift x i).natAbs):=
        Finset.sum_le_sum (fun i _=>actualLiftNatAbsSub432 _ _)
      _≤2*B:=by rw [Finset.sum_add_distrib];omega
  unfold actualFramePairFirstRoute432 actualFramePairSecondRoute432
  rw [List.length_append,actualOrderedLiftRouteLength432,actualOrderedLiftRouteLength432,
    actualOrderedLiftRouteLength432]
  exact (show (∑i:Fin 4,(lift x i).natAbs)+(∑i:Fin 4,(lift u i-lift x i).natAbs)+
      2*(∑i:Fin 4,(lift u i).natAbs)≤5*B by omega)

theorem actualOriginalFrameGuardFromFiveLiftBall432(V:Config n)
    (root:ActualFiniteSU2OverlapU01.Site n)(lift:I→LiftVector)
    (B:ℕ)(hB:∀x,∑i:Fin 4,(lift x i).natAbs≤B)
    (τ δ:ℝ)(hτ:0≤τ)
    (hWeak:∀f:FaceLabel n,toNativeSite f.1∈actualSiteBall (5*B) (toNativeSite root)→
      chord (plaquetteGroup V f.1 f.2.1 f.2.2)≤τ)
    (hδ:50*(B:ℝ)^2*τ<δ):actualAllOrderFrameGuard V root lift δ:=by
  apply actualOriginalFrameGuardFromWeakBall432 V root lift (5*B) τ δ hτ
    (actualFramePairRouteLength432 lift B hB) hWeak
  push_cast
  nlinarith only [hδ]

end Step17Source.Occupied.HardTwo
