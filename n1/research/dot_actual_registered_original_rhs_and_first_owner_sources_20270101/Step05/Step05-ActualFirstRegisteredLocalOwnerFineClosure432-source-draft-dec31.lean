import Step05ActualFirstRegisteredSelectorDistance432
import OriginalActualNativeSelectorCut851
import OriginalActualLocalOwnerClosureRawMagnitude851

/-! Original raw first selected owner fine closure, local H5
required profiles only. Neither full global strong roster nor
global weak field is assumed. Actual X is the literal signed
registered first raw evaluator. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open Step17Source.Occupied.Marked Step17Source.Occupied.Reindex
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCurvatureChord851
  XuGap.ActualPhysicalRowPriceBinding851 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualChosenSeedSector851 XuGap.ActualInnerOwnerRefinement851
  XuGap.ActualCompleteFineReserve851 XuGap.ActualFailedSelectorWitnessPrice851
  XuGap.ActualNativeSelectorCut851
open scoped BigOperators Matrix
variable (N M:ℕ+)(L:ℕ)(cutF:Paper.Lattice(N*2))(cutN:Paper.Lattice N)
(hNM:N.val=L*M.val)
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : NeZero (N*2).val:=⟨(N*2).ne_zero⟩
local instance : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
local notation "RF" => RegisteredFace(N*2).val
local notation "RB" => RegisteredBond M.val
local notation "C" => RegisteredFace M.val
local notation "K" => RegisteredFirstComplement N M
local notation "H" => ActualFirstSignedChannel432
local notation "idH" => actualFirstIdentityChannel432
variable (X:H→Input (n:=(N*2).val)(m:=M.val)(F:=RF)(B:=RB)(C:=C)(K:=K))
variable (Sf:Finset RF)(Sn:Finset RB)(Bad:Finset(NativeSite M.val))
local notation "Sites" => firstGeneratedSeedSites N M L cutF cutN X idH id Sf Sn Bad
variable (r:ℝ)(hr:0≤r)(A:ActualInnerComponent Sites r)(h:H)
local notation "Anchor" => actualFirstRawSignedPhysicalOrientedAnchor432 N M L cutN cutF (cutN+1) h
local notation "Af" => actualFirstInnerFineRows432 Sites r A Anchor

theorem actualFirstRegisteredLocalOwnerFineClosure432
    (hc:ActualHardRowConstants)(sc:ActualFirstSoftConstants)(step:ActualOrdinaryHistoryStep)
    (v:ActualPhysicalRowScalars)(U Ubar:Config (N*2).val)(W:Config M.val)
    (Q:RB→SU2)(R:ℕ)(hR:(R:ℝ)≤r/100000)
    (hX:X h=registeredFirstInput N M hc sc step v cutF cutN U Ubar W Q R)
    (hFShape:∀h q,(X h).fx q=q.1∧(X h).fμ q=orderedFaceAxis q.2 0∧(X h).fν q=orderedFaceAxis q.2 1)
    (hU:(X h).U=actualFirstRawSignedNativeField432 N cutF (cutN+1) h (X idH).U)
    (ht:(X h).t=(X idH).t)(ht0:0<(X idH).t)(hs:0<(X h).rsel)
    (hdelay:4*((X h).rsel*Real.log (2/(X h).t))≤r/50)
    (δ:ℝ)(hδ:2*δ<1)
    (hSmallLocal:∀p∈Af,∀q:RF,dist (Anchor p) (Anchor q)≤r/50→
      (actualFirstRawSignedFaceEquiv432 N cutF (cutN+1) h q)∉Sf→
      chord ((X idH).fineGroup (actualFirstRawSignedFaceEquiv432 N cutF (cutN+1) h q))≤2*δ*(X idH).t):
    (∀p∈D (X h),p∈Af→∃q∈S (X h),q∈Af∧
      p∈ball (X h).df q ((X h).rsel*Real.log (chord ((X h).fineGroup q)/(X h).t)))∧
    (∀p∈D (X h)∩Af,∀a:Fin 3,∀q:RF×Fin 3,q.1∉Af→
      (X h).t<chord ((X h).fineGroup q.1)→(X h).ell (p,a) q=0):=by
  classical
  have hpos:0<(X h).t:=by rw [ht];exact ht0
  have hd:∀p q,0≤(X h).df p q:=by
    intro p q
    rw [hX]
    exact Nat.cast_nonneg _
  have closeSeed(p q:RF)(hp:p∈Af)(hclose:dist (Anchor p) (Anchor q)≤r/50)
      (hq:(X h).t<chord ((X h).fineGroup q)):q∈Af:=by
    obtain ⟨s,hi⟩:=actualFirstSignedStrongSeedIncident432 N M L cutF cutN X Sf Sn Bad
      (cutN+1) h q hFShape hU ht ht0 δ hδ (hSmallLocal p hp q hclose) hq
    have hc0:=actualFirstInnerStrongAnchorClosure432 Sites r hr A
      (Anchor p) (Anchor q) s (Anchor q)
      ((actualFirstInnerFineRowsMem432 Sites r A Anchor p).mp hp) hi hclose (by simpa using div_nonneg hr (by norm_num:0≤(50:ℝ)))
    exact (actualFirstInnerFineRowsMem432 Sites r A Anchor q).mpr hc0.2
  constructor
  · intro p hp ha
    obtain ⟨q,hq,hpq⟩:=failed_has_strong_witness (X h).t (X h).rsel hpos hs
      (X h).df hd (fun q=>chord ((X h).fineGroup q)) p hp
    have hrad:=actualSelectorCut (X h) (r/4) 0 hpos hs.le (by linarith) q hq
    have hdist:=actualFirstRegisteredSignedSelectorDistance432 N M L cutF cutN hNM h p q
    have hdf:registeredFaceDistance p q=(X h).df p q:=by rw [hX];rfl
    rw [hdf] at hdist
    have hb: (X h).df p q≤(X h).rsel*Real.log (chord ((X h).fineGroup q)/(X h).t):=
      (Finset.mem_filter.mp hpq).2
    have hdist':dist (Anchor p) (Anchor q)≤4*(X h).df p q:=hdist
    have hclose:dist (Anchor p) (Anchor q)≤r/50:=by
      linarith [hdist',hb,hrad]
    exact ⟨q,hq,closeSeed p q ha hclose (Finset.mem_filter.mp hq).2,hpq⟩
  · intro p hp a q hout hstrong
    by_contra hne
    have hne':(registeredFirstInput N M hc sc step v cutF cutN U Ubar W Q R).ell (p,a) (q.1,q.2)≠0:=by
      simpa only [←hX,Prod.eta] using hne
    have hclose:=actualFirstRegisteredRawEllOwnerRadius432 N M L cutF cutN hNM h
      hc sc step v U Ubar W Q R r hR hr p q.1 a q.2 hne'
    exact hout (closeSeed p q.1 (Finset.mem_inter.mp hp).2 hclose hstrong)

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualFirstRegisteredLocalOwnerFineClosure432
