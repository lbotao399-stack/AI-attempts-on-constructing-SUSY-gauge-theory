import ActualOldRegisteredSignedAffectedClosure432

/-! Actual failed selector and raw ell local strong owner closure. Source-only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Reindex
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualPhysicalRowPriceBinding851 XuGap.ActualNativeCurvatureChord851
  XuGap.ActualInnerOwnerRefinement851 XuGap.ActualChosenSeedSector851
  XuGap.ActualGeneratedOwnerModulus851 XuGap.NativeSchwartz
  XuGap.ActualAffectedNativeFineSource851 XuGap.ActualAffectedNativeFineBound851
  XuGap.ActualAffectedNativeNoiseBound851 XuGap.ActualSixPhysicalRows851
  XuGap.ActualCompleteFineReserve851 XuGap.ActualFailedSelectorWitnessPrice851
  XuGap.ActualNativeFaceSelectorBall851 XuGap.ActualNativeOwnerFineCount851
noncomputable section
open scoped BigOperators
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
local notation "F" => RegisteredFace N.val
local notation "B" => RegisteredBond M.val
local notation "C" => RegisteredFace M.val
variable (Pole:ActualDiagonalPoleSplit)(step:ActualOrdinaryHistoryStep)
variable (row:ActualOrdinaryRowConstants)(v:ActualPhysicalRowScalars)
variable (U Ubar:Config N.val)(W Q:Config M.val)(R:ℕ)
variable (cutF:Paper.Lattice N)(cutC:Paper.Lattice M)(h:ActualFirstSignedChannel432)
local notation "X0" => registeredOrdinaryInput Pole step row v U Ubar W Q R
local notation "Xh" => registeredOrdinaryInput Pole step row v
  (actualOldOrdinarySignedNativeField432 N cutF U h) (actualOldOrdinarySignedNativeField432 N cutF Ubar h)
  (actualOldOrdinarySignedNativeField432 M cutC W h) (actualOldOrdinarySignedNativeField432 M cutC Q h) R
variable (Sf:Finset F)(Sn:Finset B)(Bad:Finset (NativeSite M.val))
local notation "sites" => generatedSeedSites X0 step.L (fun x=>x) Sf Sn Bad
variable (r:ℝ)(A:ActualInnerComponent sites r)(C0:originalFullSeedComponent851 sites r)
variable (hr:0≤r)(hAC:A∈actualInnerOwnersOfFull sites r C0)
variable (covered:Site N.val→Bool)(active:Link N.val→Bool)
local notation "Pr" => ActualOldOwnerProfileKey432 F B N.val
local notation "queries" => generatedProfileRows sites r C0
  actualOldOwnerProfileKind432 (actualOldOwnerProfileAnchors432 X0 step.L covered active)
variable (χ rho:ℝ→ℝ)(δ W0 cchart:ℝ)(bad:Site N.val→Bool)(rlink:Link N.val→ℝ)
variable (hLive:∀l∈queries,actualOldOwnerProfileValue432 X0 χ rho δ W0 cchart Sf Sn covered bad active rlink l≠0)
variable (ht:0<v.t)(hδ:0<δ)(hδt:2*δ≤1)(hW:0<W0)(hχ:∀u,4≤u→χ u=0)
variable (hNM:N.val=step.L*M.val)(hodd:2*((step.L-1)/2)=step.L-1)
local notation "Af" => actualOldSignedInnerFine432 X0 cutF h step.L Sf Sn Bad r A
local notation "Ab" => actualOldSignedInnerNoise432 X0 cutC h step.L Sf Sn Bad r A
local notation "Ac" => actualOldSignedInnerCoarse432 X0 cutC h step.L Sf Sn Bad r A


/-- Same actual failed selector witness and actual nonzero ell row.
The actual strict logarithmic stencil is delayed inside physical cut R. -/
theorem actualOldRegisteredSignedFineClosures432
    (hsel:0<v.rsel)(hlog:∀q∈S Xh,v.rsel*Real.log (chord (Xh.fineGroup q)/v.t)≤(R:ℝ))
    (hRad:((R/step.L+1:ℕ):ℝ)≤18*r):
    (∀ p∈D Xh,p∈Af→∃q∈S Xh,q∈Af∧p∈ball Xh.df q (v.rsel*Real.log (chord (Xh.fineGroup q)/v.t)))∧
    (∀p∈D Xh∩Af,∀a:Fin 3,∀z:F×Fin 3,z.1∉Af→v.t<chord (Xh.fineGroup z.1)→
      Xh.ell (p,a) z=0):=by
  classical
  have hOwn:∀p∈Af,∀q:F,v.t<chord (Xh.fineGroup q)→
      nativeSupDist (toNativeSite p.1) (toNativeSite q.1)≤R→q∈Af:=by
    intro p hp q hstrong hd
    let x:=actualOldSignedFineAnchor432 (M:=M) step.L cutF h p.1
    have hx:actualInnerMask sites r A x=true:=(Finset.mem_filter.mp hp).2
    have hh:=actualOldCenteredParentDist432 step.L R step.hL hNM p.1 q.1 hd
    have hd':dist x (actualOldSignedFineAnchor432 (M:=M) step.L cutF h q.1)≤18*r:=by
      unfold x actualOldSignedFineAnchor432
      rw [actualOldSignedNativeCenteredParent432 step.L step.hL hNM hodd,
        actualOldSignedNativeCenteredParent432 step.L step.hL hNM hodd]
      exact (by exact_mod_cast (actualOldNativeSignedDistUpper432 h _ _).trans hh).trans hRad
    have hs':X0.t<chord (X0.fineGroup (actualOldSignedNativeFace432 cutF h q)):=by
      rw [←actualOldRegisteredSignedFineChord432 X0 Xh cutF h (fun _=>⟨rfl,rfl,rfl⟩)
        (fun _=>⟨rfl,rfl,rfl⟩) rfl]
      exact hstrong
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,actualOldSignedStrongFineBoxOwn432 X0 step.L
      Sf Sn Bad r A C0 hr hAC covered active χ rho δ W0 cchart bad rlink hLive ht hδ hδt hχ
      cutF h (fun _=>⟨rfl,rfl,rfl⟩) x hx q hd' hs'⟩
  constructor
  · intro p hp hpA
    obtain ⟨q,hq,hball⟩:=failed_has_strong_witness v.t v.rsel ht hsel Xh.df
      (fun _ _=>Nat.cast_nonneg _) (fun q=>chord (Xh.fineGroup q)) p hp
    have hdist:= (Finset.mem_filter.mp hball).2
    have hd:nativeSupDist (toNativeSite p.1) (toNativeSite q.1)≤R:=by
      rw [nativeSupSymm]
      exact_mod_cast hdist.trans (hlog q hq)
    exact ⟨q,hq,hOwn p hpA q (Finset.mem_filter.mp hq).2 hd,hball⟩
  · intro p hp a z hnot hs
    by_contra hn
    apply hnot
    have hd:=actualOldCanonicalGaugeCoefficientSupport432 _
      (actualOldOrdinarySignedNativeField432 N cutF U h) cutF R p.1 z.1.1 p.2 z.1.2 a z.2 hn
    exact hOwn p (Finset.mem_inter.mp hp).2 z.1 hs hd

end
end Step17Source.Occupied.Marked
