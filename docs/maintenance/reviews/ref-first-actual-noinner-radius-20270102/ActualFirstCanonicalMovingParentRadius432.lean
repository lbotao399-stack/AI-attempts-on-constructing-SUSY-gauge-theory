import Step05ActualFirstSignedPhysicalParentRadius432
import ActualFirstReferenceFineAffineStructuralPotential432
import Step05ActualFirstTrueSignedOwnerGeometry432
import ActualFirstRecordHardReadRootPaths432
import ActualFirstFlatSignedFinalRoot432
import B7ActualOldNoisePotentialRouteRadius432

/-! Actual first moving parent radii for the direct NoInner caller.
The actual retained ell and full noise hard-half support remain fixed;
this is a source candidate, not a replay certificate. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open Step17Source.Occupied.Marked Step17Source.Occupied.Reindex
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
 XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualGeneratedSeedGeometry851
 XuGap.ActualNativeFaceSelectorBall851
open scoped BigOperators
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : NeZero (N*2).val:=⟨(N*2).ne_zero⟩
local instance : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
variable (L:ℕ)(cutF:Paper.Lattice(N*2))(cutN:Paper.Lattice N)(hNM:N.val=L*M.val)
variable (h:ActualFirstSignedChannel432)
local notation "Ph"=>fun x=>compoundNativeParent N M L cutN
  (actualFirstSignedFineSiteAt432 N h (cutN+1) (siteEquiv (N*2) cutF x))

/-- Both true stored endpoints occur along the original route,
including reversed steps. The bound is in the signed compound
parent metric, not the raw lattice metric. -/
theorem actualFirstSignedStoredBothParentRadius432
    (x:Site(N*2).val)(p:List Step)(e:Link(N*2).val)(he:e∈routeStoredLinks x p):
    dist (Ph x) (Ph e.1)≤(p.length:ℝ) ∧
    dist (Ph x) (Ph (advance e.1 e.2))≤(p.length:ℝ):=by
  induction p generalizing x with
  | nil=>simp [routeStoredLinks] at he
  | cons s p ih=>
    rcases List.mem_cons.mp (show e∈routeStoredLink x s::routeStoredLinks (stepEnd x s) p from he) with h0|h0
    · subst e
      cases s with
      | inl i=>
        simp only [routeStoredLink,List.length_cons,dist_self]
        have hp:=actualFirstSignedPhysicalParentStepRadius432 L cutF cutN hNM h x (.inl i)
        exact ⟨by positivity,by simpa only [stepEnd] using hp.trans (by positivity: (1:ℝ)≤(p.length:ℝ)+1)⟩
      | inr i=>
        simp only [routeStoredLink,advance_retreat,List.length_cons,dist_self]
        have hp:=actualFirstSignedPhysicalParentStepRadius432 L cutF cutN hNM h x (.inr i)
        exact ⟨by simpa only [stepEnd] using hp.trans (by positivity: (1:ℝ)≤(p.length:ℝ)+1),by positivity⟩
    · obtain ⟨h1,h2⟩:=ih (stepEnd x s) h0
      have hs:=actualFirstSignedPhysicalParentStepRadius432 L cutF cutN hNM h x s
      have ht1:=dist_triangle (Ph x) (Ph (stepEnd x s)) (Ph e.1)
      have ht2:=dist_triangle (Ph x) (Ph (stepEnd x s)) (Ph (advance e.1 e.2))
      push_cast
      exact ⟨by linarith,by linarith⟩

/-- Signed stored lower site is the signed image of one of the
two original positive endpoints, even when the axis is reversed. -/
theorem actualFirstSignedStoredLowerParent432(e:Link(N*2).val):
    compoundNativeParent N M L cutN
      (actualFirstSignedFineStoredAt432 N h (cutN+1) (siteEquiv (N*2) cutF e.1,e.2)).1=
      if h.2 e.2 then Ph e.1 else Ph (advance e.1 e.2):=by
  unfold actualFirstSignedFineStoredAt432
  rw [advance_equal,actualFirstSignedFineSiteAtUnitRebuilt432]
  cases hs:h.2 e.2 <;> simp [hs]

/-- Exact hPotF of actualFirstTrueSelectedNoInnerDirect432. -/
theorem actualFirstCanonicalFineMovingParentRadius432
    (R:ℕ)(p:RegisteredFace(N*2).val)(e:FineLink N)
    (he:e∈actualFirstSignedFineParentPotential432 N cutF (cutN+1) R h p):
    dist (actualFirstRawSignedPhysicalOrientedAnchor432 L cutN cutF (cutN+1) h p)
      (compoundNativeParent N M L cutN e.1)≤(R:ℝ)+4:=by
  classical
  obtain ⟨ep,hep,rfl⟩:=Finset.mem_image.mp he
  obtain ⟨en,hen,rfl⟩:=Finset.mem_image.mp hep
  obtain ⟨q,hq,hread⟩:=Finset.mem_biUnion.mp hen
  have hq0:dist (Ph p.1) (Ph q.1)≤(R:ℝ):=by
    rcases Finset.mem_insert.mp hq with hq|hq
    · subst q;simp
    · obtain ⟨z,hz,hend⟩:=(Finset.mem_filter.mp hq).2
      rw [←hend]
      exact (actualFirstSignedPhysicalParentPathRadius432 L cutF cutN hNM h p.1 _).trans (by exact_mod_cast hz)
  have hr:=actualFirstSignedStoredBothParentRadius432 L cutF cutN hNM h q.1
      (nativeSelectedFaceRoute (orderedFaceAxis q.2 0) (orderedFaceAxis q.2 1)) en
      (List.mem_toFinset.mp hread)
  have h4:(nativeSelectedFaceRoute (orderedFaceAxis q.2 0) (orderedFaceAxis q.2 1)).length=4:=rfl
  rw [h4] at hr
  rw [actualFirstSignedStoredLowerParent432]
  unfold actualFirstRawSignedPhysicalOrientedAnchor432
  cases hh:h.2 en.2 <;> simp only [hh,if_true,if_false]
  · linarith [dist_triangle (Ph p.1) (Ph q.1) (Ph (advance en.1 en.2)),hr.2]
  · linarith [dist_triangle (Ph p.1) (Ph q.1) (Ph en.1),hr.1]

/-- Actual physical-route read prefix on the same signed parent.
No assumption of parent equivariance off root grid. -/
theorem actualFirstSignedPhysicalPrefixParentRadius432
    (x y:Paper.Lattice(N*2))(p:List Step)
    (hy:actualOccupiedPaperRouteEnd x p=y):
    dist (compoundNativeParent N M L cutN (actualFirstSignedFineSiteAt432 N h (cutN+1) x))
      (compoundNativeParent N M L cutN (actualFirstSignedFineSiteAt432 N h (cutN+1) y))≤(p.length:ℝ):=by
  let xn:=(siteEquiv (N*2) cutF).symm x
  have hx:siteEquiv (N*2) cutF xn=x:=Equiv.apply_symm_apply _ _
  rw [←hx,←hy,←actualReferenceNativeSiteRoute432]
  exact actualFirstSignedPhysicalParentPathRadius432 L cutF cutN hNM h xn p

/-- The canonical record path cap in the literal native table.
The old ordinary proof of the exact all-order lift length is
reused before hard expansion, not its physical parent. -/
theorem actualFirstCanonicalMIDRecordCap432 {I:Type}[Fintype I][Nonempty I][DecidableEq I]
    {J:ℕ}(D:ActualFirstProtectedBondRecord432 N (I:=I) L J)(P:ℕ)
    (hLift:∀x:I,∀i:Fin 4,|D.lift x i|≤(P:ℤ)):
    actualFirstRecordMIDReadPathCap432 D≤16*P+2*L:=by
  have hs:∀x:I,(canonicalRoute (D.lift x)).length≤4*P:=by
    intro x
    rw [canonicalRoute_length]
    calc
      _≤∑i:Fin 4,P:=Finset.sum_le_sum (fun i _=>by exact_mod_cast (hLift x i))
      _=_:=by simp
  have hp:∀x:I,∀o:FrameOrder,(actualOrderedLiftRoute o (D.lift x)).length≤4*P:=by
    intro x o
    rw [actualOldActualOrderedLiftRouteLength432,←canonicalRoute_length]
    exact hs x
  have hpair:∀x y:I,∀o:FrameOrder,
      (actualOrderedLiftRoute o (D.lift y-D.lift x)).length≤8*P:=by
    intro x y o
    rw [actualOldActualOrderedLiftRouteLength432]
    calc
      _≤∑i:Fin 4,2*P:=Finset.sum_le_sum (fun i _=>by
        have hx:=abs_le.mp (hLift x i)
        have hy:=abs_le.mp (hLift y i)
        change (D.lift y i-D.lift x i).natAbs≤2*P
        omega)
      _=_:=by simp;nlinarith
  have hc:actualFirstRecordCanonicalMax432 D≤4*P:=Finset.sup_le (fun x _=>hs x)
  have hpr:actualFirstRecordPrelimMax432 D≤4*P:=Finset.sup_le (fun p _=>hp p.1 p.2)
  have hpa:actualFirstRecordPairMax432 D≤8*P:=Finset.sup_le (fun p _=>hpair p.1 p.2.1 p.2.2)
  unfold actualFirstRecordMIDReadPathCap432
  omega

/-- Every actual noise potential's signed lower stored endpoint
has the same true signed raw-left-root radius. This is the exact
hard-two+soft geometry, not a single N ordinary source. -/
theorem actualFirstCanonicalNoiseRootMovingParentRadius432
    {I:Type}[Fintype I][Nonempty I][DecidableEq I]{J:ℕ}
    (D:ActualFirstProtectedBondRecord432 N (I:=I) L J)(P:ℕ)
    (hLift:∀x:I,∀i:Fin 4,|D.lift x i|≤(P:ℤ))
    (e:FineLink N)(he:e∈actualFirstSignedPotentialAt432 N h (cutN+1)
      (actualFirstReferenceNoisePotential432 N cutN D.rootL D.rootR D.lift L J D.axis)):
    dist (compoundNativeParent N M L cutN (actualFirstSignedFineSiteAt432 N h (cutN+1)
      (actualFirstRecordRawHardRoot432 cutN D))) (compoundNativeParent N M L cutN e.1)≤
      (32*(P:ℝ)+4*(L:ℝ)+2):=by
  classical
  obtain ⟨e0,he0,rfl⟩:=Finset.mem_image.mp he
  obtain ⟨p,hp,hend⟩:=actualFirstRecordHardReadPrefix432 cutN D e0 he0
  have hcap:=actualFirstCanonicalMIDRecordCap432 L D P hLift
  have hlen:p.length≤32*P+4*L+1:=by omega
  let en:=(siteEquiv (N*2) cutF).symm e0.1
  have hen:siteEquiv (N*2) cutF en=e0.1:=Equiv.apply_symm_apply _ _
  have d0:=actualFirstSignedPhysicalPrefixParentRadius432 L cutF cutN hNM h _ _ p hend
  have d1:=actualFirstSignedPhysicalParentStepRadius432 L cutF cutN hNM h en (.inl e0.2)
  have hh: (p.length:ℝ)≤32*(P:ℝ)+4*(L:ℝ)+1:=by exact_mod_cast hlen
  change dist _ (compoundNativeParent N M L cutN
    (actualFirstSignedFineStoredAt432 N h (cutN+1) e0).1)≤_
  rw [show e0=(siteEquiv (N*2) cutF en,e0.2) from Prod.ext hen.symm rfl,
    actualFirstSignedStoredLowerParent432]
  rw [←hen] at d0
  have dt:=dist_triangle (compoundNativeParent N M L cutN (actualFirstSignedFineSiteAt432 N h (cutN+1)
    (actualFirstRecordRawHardRoot432 cutN D))) (Ph en) (Ph (advance en e0.2))
  cases hs:h.2 e0.2 <;> simp only [hs,if_true,if_false]
  · simp only [stepEnd] at d1
    linarith
  · linarith

/-- True signed left root is exactly the original coarse oriented
anchor. The signed output cut cancels in its actual native coordinates.
No sign-parent covariance away from the fixed root grid is used. -/
theorem actualFirstCanonicalNoiseLeftAnchor432
    (hL:0<L)(cutOut:Paper.Lattice M)(b:RegisteredBond M.val):
    compoundNativeParent N M L cutN (actualFirstSignedFineSiteAt432 N h (cutN+1)
      (Paper.fineSite (siteEquiv N cutN (fineCenter L hL hNM b.1))))=
      actualOldSignedCoarseAnchor432 cutOut h b.1:=by
  let u:Paper.Lattice M:=actualFirstSignedSite432 h (toNativeSite b.1)
  let y:Site M.val:=(siteEquiv M (fun _=>-1)).symm u
  have hy:toNativeSite y=u:=by
    funext i
    have hv:=congrFun ((siteEquiv M (fun _=>-1)).apply_symm_apply u) i
    rw [site_apply,finEquiv_cast] at hv
    simpa [toNativeSite,y] using hv
  have hroot:Paper.fineSite (siteEquiv N cutN (fineCenter L hL hNM y))=
      actualFirstRawHardCoarseRoot432 L cutN u:=by
    rw [actualFirstNativeRootOnGrid432 N M L hL hNM cutN y]
    change Paper.fineSite (actualFirstMIDRootGrid432 N M L cutN (toNativeSite y))=_
    rw [hy,actualFirstRawRootGridRebind432]
  calc
    _=compoundNativeParent N M L cutN (actualFirstRawHardCoarseRoot432 L cutN u):=by
      rw [actualFirstSignedFineOddRoot432,actualFirstNativeRootOnGrid432 N M L hL hNM cutN b.1,
        actualFirstMIDRootGridSigned432 N M L hNM,actualFirstRawRootGridRebind432 N M L]
      rfl
    _=u:=by
      rw [←hroot,actualFirstCompoundParentNativeRoot432 N M L hL hNM cutN y]
      exact hy
    _=_:=by
      unfold actualOldSignedCoarseAnchor432 actualOldSignedNativeOrientedStart432
      let yy:Site M.val:=(siteEquiv M cutOut).symm
        (actualFirstSignedMidSiteAt432 M h (cutOut+1) (siteEquiv M cutOut b.1))
      change u=toNativeSite yy
      have hv:siteEquiv M cutOut yy=(cutOut+1)+u:=by
        dsimp [yy]
        rw [Equiv.apply_symm_apply]
        unfold actualFirstSignedMidSiteAt432
        congr 1
        change actualFirstSignedSite432 h (siteEquiv M cutOut b.1-(cutOut+1))=u
        congr 1
        funext i
        rw [site_apply,finEquiv_cast]
        simp [toNativeSite]
        abel
      funext i
      have ht:=congrFun hv i
      rw [site_apply,finEquiv_cast] at ht
      simp only [Pi.add_apply,Pi.one_apply] at ht
      change u i=toNativeSite yy i
      simp only [toNativeSite]
      exact add_right_cancel (show u i+(cutOut i+1)=(↑(coord yy i).val:ZMod M.val)+(cutOut i+1) by
        calc _=cutOut i+1+u i:=by abel
             _=_:=by rw [←ht];abel)

/-- Exact hPotB for the actual measured original table on the
canonical fixed rectangle. No sampled frame/order value is changed. -/
theorem actualFirstCanonicalNoiseMovingParentRadius432
    {I:Type}[Fintype I][Nonempty I][DecidableEq I]
    (step:ActualOrdinaryHistoryStep)(hNMstep:N.val=step.L*M.val)
    (Ucopy:Paper.GaugeField(N*2))
    (T:ActualFirstProtectedReferenceTable432 N M (I:=I) step hNMstep cutN (cutN+1) Ucopy)
    (cutOut:Paper.Lattice M)(P:ℕ)
    (hLift:∀b:RegisteredBond M.val,∀x:I,∀i:Fin 4,|(T.data h b).lift x i|≤(P:ℤ))
    (b:RegisteredBond M.val)(e:FineLink N)
    (he:e∈actualFirstSignedNoiseParentPotential432 N M (cutN+1)
      (actualFirstMeasuredReferencePotentialB432 N M T) h b):
    dist (actualOldSignedCoarseAnchor432 cutOut h b.1)
      (compoundNativeParent N M step.L cutN e.1)≤32*(P:ℝ)+4*(step.L:ℝ)+2:=by
  let D:=T.data h b
  have hr:=actualFirstCanonicalNoiseRootMovingParentRadius432 step.L cutF cutN hNMstep h D P (hLift b) e he
  change dist (compoundNativeParent N M step.L cutN (actualFirstSignedFineSiteAt432 N h (cutN+1)
    (Paper.fineSite (siteEquiv N cutN D.rootL)))) (compoundNativeParent N M step.L cutN e.1)≤_ at hr
  rw [show D.rootL=fineCenter step.L step.hL hNMstep b.1 from T.rootL h b,
    actualFirstCanonicalNoiseLeftAnchor432 step.L cutN hNMstep h step.hL cutOut b] at hr
  exact hr

end Step17Source.Occupied.HardTwo
