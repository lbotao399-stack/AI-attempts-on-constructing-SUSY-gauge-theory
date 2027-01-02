import ActualFirstNativeHardPhysicalUltraBase432
import ActualFirstNativeHardQ1Ultra432

/-! ActualFirstNativeFlatStationaryRowZero432 exact physical source -/

/-! On the literal native full first stationary row, zero fine squares
give actual physical closed hard cochain in each color. Zero noise row
gives the same actual shared protected Q1, in particular the exact
positive identity orientation. No generic Gram assumption. -/
namespace Step17Source.Occupied.HardTwo
open Step17Source.Occupied.Marked Step17Source.Occupied.Reindex
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeAdditiveAxialCurl851
noncomputable section
variable (N M:ℕ+)(L J:ℕ)(hL:0<L)(hNM:N.val=L*M.val)
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : NeZero (N*2).val:=⟨(N*2).ne_zero⟩
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]

def actualFirstNativeReferenceChannel432:ActualFirstSignedChannel432:=
  (Equiv.refl _,fun _=>true)

theorem actualFirstNativeReferenceHardPull432(cutF:Paper.Lattice (N*2))(center:Paper.Lattice N)
    (A:ActualFirstNativePotential432 (N*2).val):
    actualFirstNativeSignedHardPotential432 N cutF center actualFirstNativeReferenceChannel432 A=A:=by
  have hS (z:Paper.Lattice (N*2)):
      actualFirstSignedSite432 actualFirstNativeReferenceChannel432 z=z:=by
    funext j
    simp [actualFirstSignedSite432,actualFirstNativeReferenceChannel432]
  have hPaper (p:Paper.Lattice (N*2)×Fin 4):
      actualFirstSignedFineStoredAt432 N actualFirstNativeReferenceChannel432 center p=p:=by
    rcases p with ⟨z,j⟩
    change (Paper.fineSite center+actualFirstSignedSite432 actualFirstNativeReferenceChannel432
      (z-Paper.fineSite center),j)=(z,j)
    rw [hS]
    congr 1
    abel
  funext e
  have hStore:actualFirstSignedFineNativeStored432 N cutF center actualFirstNativeReferenceChannel432 e.1=e.1:=by
    unfold actualFirstSignedFineNativeStored432
    rw [hPaper]
    exact Prod.ext (Equiv.symm_apply_apply _ _) rfl
  change A (actualFirstSignedFineNativeStored432 N cutF center actualFirstNativeReferenceChannel432 e.1,e.2)=A e
  rw [hStore]

theorem actualFirstNativeUncutE1CurlZero432
    (cutF:Paper.Lattice (N*2))(cutN:Paper.Lattice N)
    (S:ActualFirstSignedChannel432→ActualFirstSharedProtectedSiteTable432 N M L J (I:=I))
    (κ:ℝ)(A:ActualFirstNativePotential432 (N*2).val)
    (h0:actualFirstNativeUncutE1432 N M L J hL hNM cutF cutN S κ A 0=0):
    ∀x:Site (N*2).val,∀i j:Fin 4,∀c:Fin 3,curl (fun e=>A (e,c)) x i j=0:=by
  intro x i j c
  have hp:∀a b:Fin 4,a<b→curl (fun e=>A (e,c)) x a b=0:=by
    intro a b h
    let f:=actualOldPositivePairHistTwo432 a b h
    have hh:=congrFun h0 (.inl ((x,f),c))
    change curl (fun e=>A (e,c)) x (orderedFaceAxis f 0) (orderedFaceAxis f 1)=0 at hh
    rw [(actualOldPositivePairHistTwoAxes432 a b h).1,(actualOldPositivePairHistTwoAxes432 a b h).2] at hh
    exact hh
  rcases lt_trichotomy i j with h|h|h
  · exact hp i j h
  · subst j;simp [curl]
  · have hS:curl (fun e=>A (e,c)) x i j= -curl (fun e=>A (e,c)) x j i:=by unfold curl;ring
    rw [hS,hp j i h,neg_zero]

theorem actualFirstNativeUncutE1QZero432
    (cutF:Paper.Lattice (N*2))(cutN:Paper.Lattice N)
    (S:ActualFirstSignedChannel432→ActualFirstSharedProtectedSiteTable432 N M L J (I:=I))
    (κ:ℝ)(hκ:0<κ)(A:ActualFirstNativePotential432 (N*2).val)
    (h0:actualFirstNativeUncutE1432 N M L J hL hNM cutF cutN S κ A 0=0):
    ∀h b c,actualFirstNativeSharedLinearQ1432 N M L J hL hNM cutF cutN S h A b c=0:=by
  intro h b c
  have hh:=congrFun h0 (.inr (h,b,c))
  simp [actualFirstNativeUncutE1432,actualFirstNativeSignedCoarsePotential432] at hh
  have hne:(1/Real.sqrt 384*Real.sqrt κ:ℝ)≠0:=by
    exact mul_ne_zero (div_ne_zero one_ne_zero (Real.sqrt_ne_zero'.mpr (by norm_num)))
      (Real.sqrt_ne_zero'.mpr hκ)
  exact hh.resolve_left (Real.sqrt_ne_zero'.mpr hκ)

end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualFirstNativeReferenceHardPull432
#print axioms Step17Source.Occupied.HardTwo.actualFirstNativeUncutE1CurlZero432
#print axioms Step17Source.Occupied.HardTwo.actualFirstNativeUncutE1QZero432

/-! ActualFirstNativeTreeRootCaseCore432 exact physical source -/

/-! True first physical hard-fine tree kernel at sufficiently large
period, with actual chosen forest routes and exact compound root case.
The zero full raw Wilson/noise row implies every active raw edge zero.
The supplied root case must be populated from the actual chosen forest
parent alignment and compound crossing, not arbitrary root choices.
Finite positive H follows after exact basis/matrix binding. -/
namespace Step17Source.Occupied.HardTwo
open Step17Source.Occupied.Marked Step17Source.Occupied.Reindex
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeAdditiveAxialCurl851 XuGap.ActualNativeGroupedPathPrice851
open scoped BigOperators
noncomputable section
variable (N M:ℕ+)(L J:ℕ)(hL:0<L)(hNM:N.val=L*M.val)
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : NeZero (N*2).val:=⟨(N*2).ne_zero⟩
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]

/-- The true native chosen forest coincident roots or actual one
positive output bond's two hard odd roots. Separate supplier is the
actual hard+soft parent crossing theorem and selected tree receipt. -/
def ActualFirstNativeTreeRootCase432(cutF:Paper.Lattice (N*2))(cutN:Paper.Lattice N)
    (S:ActualFirstSignedChannel432→ActualFirstSharedProtectedSiteTable432 N M L J (I:=I))
    (F:ActualAuxiliaryForestPaths (N*2).val)(e:Link (N*2).val):Prop:=
  F.root (advance e.1 e.2)=F.root e.1 ∨
  ∃b:Link M.val,
    let D:=actualFirstSharedSiteBondRecord432 N M L J (S actualFirstNativeReferenceChannel432) hL hNM b
    F.root e.1=actualFirstNativeHardRoot432 N cutF cutN D.rootL ∧
    F.root (advance e.1 e.2)=actualFirstNativeHardRoot432 N cutF cutN D.rootR

end
end Step17Source.Occupied.HardTwo

/-! ActualFirstNativeTreeRootCaseFromCompound432 exact physical source -/

/-! Exact native actual selected hard-fine forest root case from
the literal hard parity/centered MID compound parent, not independent
root choices nor inferred crossing by aliased modular endpoints. -/
namespace Step17Source.Occupied.HardTwo
open Step17Source.Occupied.Marked Step17Source.Occupied.Reindex
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualRepairCompatiblePair851 XuGap.ActualReplicaPlaquette851
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualReplicaParent851
noncomputable section
variable (N M:ℕ+)(L J:ℕ)(hL:0<L)(hNM:N.val=L*M.val)
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : NeZero (N*2).val:=⟨(N*2).ne_zero⟩
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]

def actualFirstNativeFinalParent432(cutF:Paper.Lattice (N*2))(cutN:Paper.Lattice N)
    (x:Site (N*2).val):Site M.val:=
  fromNativeSite (compoundNativeParent N M L cutN (siteEquiv (N*2) cutF x))

theorem actualFirstNativeSiteOfUnitStep432(z:Paper.Lattice M)(i:Fin 4):
    fromNativeSite (z+Paper.unitStep i)=advance (fromNativeSite z) i:=by
  apply siteCoordInjective
  intro j
  rw [fromNativeSiteCoord,coordAdvance]
  by_cases h:i=j
  · subst j
    simp only [if_true,Pi.add_apply,Paper.unitStep,Pi.single_eq_same]
    rw [←finEquiv_cast,map_add,finEquiv_cast,fromNativeSiteCoord]
    simp
  · simp [Paper.unitStep,Pi.single_apply,h,Ne.symm h,fromNativeSiteCoord]

theorem actualFirstNativeFinalParentStep432(hNM:N.val=L*M.val)(cutF:Paper.Lattice (N*2))(cutN:Paper.Lattice N)
    (x:Site (N*2).val)(i:Fin 4):
    actualFirstNativeFinalParent432 N M L cutF cutN (advance x i)=
      if actualFirstCompoundCrosses432 N L cutN (siteEquiv (N*2) cutF x) i then
        advance (actualFirstNativeFinalParent432 N M L cutF cutN x) i
      else actualFirstNativeFinalParent432 N M L cutF cutN x:=by
  classical
  unfold actualFirstNativeFinalParent432
  rw [advance_equal]
  change fromNativeSite (actualFirstCenteredCompoundParent432 N M L cutN
      (siteEquiv (N*2) cutF x+Paper.unitStep i))=_
  rw [actualFirstCompoundParentStep432 N M L cutN hNM]
  split_ifs with h
  · exact actualFirstNativeSiteOfUnitStep432 M _ i
  · rfl

theorem actualFirstNativeTreeRootCaseFromParent432
    (cutF:Paper.Lattice (N*2))(cutN:Paper.Lattice N)
    (S:ActualFirstSignedChannel432→ActualFirstSharedProtectedSiteTable432 N M L J (I:=I))
    (F:ActualAuxiliaryForestPaths (N*2).val)
    (hRoot:∀x,F.root x=actualFirstNativeHardRoot432 N cutF cutN
      (fineCenter L hL hNM (actualFirstNativeFinalParent432 N M L cutF cutN x)))
    (e:Link (N*2).val):
    ActualFirstNativeTreeRootCase432 N M L J hL hNM cutF cutN S F e:=by
  classical
  by_cases h:actualFirstCompoundCrosses432 N L cutN (siteEquiv (N*2) cutF e.1) e.2
  · right
    let b:Link M.val:=(actualFirstNativeFinalParent432 N M L cutF cutN e.1,e.2)
    refine ⟨b,hRoot e.1,?_⟩
    rw [hRoot (advance e.1 e.2),actualFirstNativeFinalParentStep432 N M L hNM cutF cutN e.1 e.2,if_pos h]
    rfl
  · left
    rw [hRoot (advance e.1 e.2),hRoot e.1,actualFirstNativeFinalParentStep432 N M L hNM cutF cutN e.1 e.2,if_neg h]

end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualFirstNativeTreeRootCaseFromParent432

/-! ActualFirstNativeUncutTreeKernel432 exact physical source -/

/-! True first physical hard-fine tree kernel at sufficiently large
period, with actual chosen forest routes and exact compound root case.
The zero full raw Wilson/noise row implies every active raw edge zero.
The supplied root case must be populated from the actual chosen forest
parent alignment and compound crossing, not arbitrary root choices.
Finite positive H follows after exact basis/matrix binding. -/
namespace Step17Source.Occupied.HardTwo
open Step17Source.Occupied.Marked Step17Source.Occupied.Reindex
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeAdditiveAxialCurl851 XuGap.ActualNativeGroupedPathPrice851 XuGap.ActualPhysicalFlatSymbolEntry851
open scoped BigOperators
noncomputable section
variable (N M:ℕ+)(L J:ℕ)(hL:0<L)(hNM:N.val=L*M.val)
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : NeZero (N*2).val:=⟨(N*2).ne_zero⟩
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]

theorem actualFirstNativeTreeEdgePathLength432(F:ActualAuxiliaryForestPaths (N*2).val)
    (e:Link (N*2).val):
    (actualFirstNativeTreeEdgePath432 F e).length≤2*F.bound+1:=by
  have hr(p:List Step):(reverseGaugeRoute p).length=p.length:=by
    induction p with
    | nil=>rfl
    | cons s p ih=>simp [reverseGaugeRoute,ih]
  simp only [actualFirstNativeTreeEdgePath432,List.length_append,List.length_cons,List.length_nil,hr]
  have h1:=F.length_bound e.1
  have h2:=F.length_bound (advance e.1 e.2)
  omega

theorem actualFirstNativeUncutTreeKernel432
    (cutF:Paper.Lattice (N*2))(cutN:Paper.Lattice N)
    (S:ActualFirstSignedChannel432→ActualFirstSharedProtectedSiteTable432 N M L J (I:=I))
    (F:ActualAuxiliaryForestPaths (N*2).val)
    (R:ℕ)(hR:2*R<(N*2).val)(htreeR:2*F.bound+1≤R)(hconnR:2*L≤R)
    (hRootCase:∀e:Link (N*2).val,ActualFirstNativeTreeRootCase432 N M L J hL hNM cutF cutN S F e)
    (κ:ℝ)(hκ:0<κ)(A:ActualFirstNativePotential432 (N*2).val)
    (hTree:∀x:Site (N*2).val,∀e∈actualRouteReads (F.root x) (F.route x),∀c:Fin 3,A (e,c)=0)
    (h0:actualFirstNativeUncutE1432 N M L J hL hNM cutF cutN S κ A 0=0):A=0:=by
  have hCurl:=actualFirstNativeUncutE1CurlZero432 N M L J hL hNM cutF cutN S κ A h0
  have hQ:=actualFirstNativeUncutE1QZero432 N M L J hL hNM cutF cutN S κ hκ A h0
  funext q
  let a:Cochain (N*2).val:=fun e=>A (e,q.2)
  let p:=actualFirstNativeTreeEdgePath432 F q.1
  let x:=F.root q.1.1
  have hRead:sumSigned a x p=A q:=by
    change sumSigned a (F.root q.1.1) (actualFirstNativeTreeEdgePath432 F q.1)=a q.1
    exact actualFirstNativeTreeEdgePathRead432 F a (fun v e he=>hTree v e he q.2) q.1
  have hEnd:endSigned x p=F.root (advance q.1.1 q.1.2):=
    actualFirstNativeTreeEdgePathEnd432 F q.1
  have hp:p.length≤R:=(actualFirstNativeTreeEdgePathLength432 N F q.1).trans htreeR
  rcases hRootCase q.1 with hr|⟨b,hl,hr⟩
  · have he:endSigned x p=endSigned x []:=by rw [hEnd,hr];rfl
    have hLift:=actualFirstBoundedEndpointSameLift432 R hR x p [] hp (by simp) he
    have h:=actualFirstClosedSameLift432 a (fun v i j=>hCurl v i j q.2) x p [] hLift
    rw [hRead] at h
    exact h
  · let D:=actualFirstSharedSiteBondRecord432 N M L J (S actualFirstNativeReferenceChannel432) hL hNM b
    let r:List Step:=List.replicate (2*L) (.inl D.axis)
    have hStraight:endSigned (actualFirstNativeHardRoot432 N cutF cutN D.rootL) r=
        actualFirstNativeHardRoot432 N cutF cutN D.rootR:=by
      exact actualFirstNativeHardRootSpacing432 N cutF cutN D
    have he:endSigned x p=endSigned x r:=by
      rw [hEnd]
      change F.root (advance q.1.1 q.1.2)=endSigned (F.root q.1.1) r
      rw [hl,hr,hStraight]
    have hLift:=actualFirstBoundedEndpointSameLift432 R hR x p r hp (by simpa [r] using hconnR) he
    have h:=actualFirstClosedSameLift432 a (fun v i j=>hCurl v i j q.2) x p r hLift
    rw [hRead] at h
    have hQb:=hQ actualFirstNativeReferenceChannel432 b q.2
    unfold actualFirstNativeSharedLinearQ1432 at hQb
    rw [actualFirstNativeReferenceHardPull432 N cutF (cutN+1) A] at hQb
    change actualFirstRecordRootedBondLinear432 D (actualFirstNativeHardMidScalar432 N cutF cutN a)=0 at hQb
    rw [actualFirstNativeHardClosedProtectedStraight432 N cutF cutN hL D a
      (fun v i j=>hCurl v i j q.2)] at hQb
    change A q=sumSigned a (F.root q.1.1) r at h
    rw [hl] at h
    exact h.trans hQb

end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualFirstNativeUncutTreeKernel432
