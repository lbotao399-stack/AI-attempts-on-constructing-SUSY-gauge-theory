import ActualOldRegisteredFinePathParentSupport432
import ActualOldSignedBoxOwnerMasks432
import OriginalActualAffectedNativeFineBound851
import OriginalActualAffectedNativeNoiseBound851

/-! Same original registered old signed row and exact chosen physical
sectors: affected M_f→fineCoef and M_n paths remain in this inner owner
for strong input. No arbitrary P path price or alternate predictor.
Source-only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Reindex
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualPhysicalRowPriceBinding851 XuGap.ActualNativeCurvatureChord851
  XuGap.ActualInnerOwnerRefinement851 XuGap.ActualChosenSeedSector851
  XuGap.ActualGeneratedOwnerModulus851 XuGap.NativeSchwartz
  XuGap.ActualAffectedNativeFineSource851 XuGap.ActualAffectedNativeFineBound851
  XuGap.ActualAffectedNativeNoiseBound851 XuGap.ActualSixPhysicalRows851
noncomputable section
open scoped BigOperators
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
local notation "F" => RegisteredFace N.val
local notation "B" => RegisteredBond M.val
local notation "C" => RegisteredFace M.val
variable (S:ActualDiagonalPoleSplit)(step:ActualOrdinaryHistoryStep)
variable (row:ActualOrdinaryRowConstants)(v:ActualPhysicalRowScalars)
variable (U Ubar:Config N.val)(W Q:Config M.val)(R:ℕ)
variable (cutF:Paper.Lattice N)(cutC:Paper.Lattice M)(h:ActualFirstSignedChannel432)
local notation "X0" => registeredOrdinaryInput S step row v U Ubar W Q R
local notation "Xh" => registeredOrdinaryInput S step row v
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

theorem actualOldRegisteredSignedAffectedFineNoiseClosure432
    (Aff:Finset C)(hAff:Aff⊆Ac)(hRad:2*((R/step.L+1:ℕ):ℝ)≤18*r):
    (∀ q∈affectedSlots Aff,∀ z:F×Fin 3,z.1∉Af→v.t<chord (Xh.fineGroup z.1) →
      ∀ p:FC F,Xh.M (.inl p) q=0 ∨ fineCoef Xh z p=0) ∧
    (∀ q∈affectedSlots Aff,∀ z:BC B,z.1∉Ab→2*W0*v.t<chord (Xh.noiseGroup z.1) →
      Xh.M (.inr z) q=0):=by
  classical
  constructor
  · intro q hq z hz hs p
    by_cases hm:Xh.M (.inl p) q=0
    · exact Or.inl hm
    · right
      by_contra hf
      apply hz
      let x:=actualOldSignedCoarseAnchor432 cutC h q.1.1
      have hqA:q.1∈Ac:=hAff (Finset.mem_product.mp hq).1
      have hx:actualInnerMask sites r A x=true:=(Finset.mem_filter.mp hqA).2
      have hd:=actualOldRegisteredMfFinePathPhysicalCut432 S step row v
        (actualOldOrdinarySignedNativeField432 N cutF U h) (actualOldOrdinarySignedNativeField432 N cutF Ubar h)
        (actualOldOrdinarySignedNativeField432 M cutC W h) (actualOldOrdinarySignedNativeField432 M cutC Q h)
        R cutF cutC h hNM hodd z p q hm hf
      have hs':X0.t<chord (X0.fineGroup (actualOldSignedNativeFace432 cutF h z.1)):=by
        rw [←actualOldRegisteredSignedFineChord432 X0 Xh cutF h (fun _=>⟨rfl,rfl,rfl⟩)
          (fun _=>⟨rfl,rfl,rfl⟩) rfl]
        exact hs
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,actualOldSignedStrongFineBoxOwn432 X0 step.L
        Sf Sn Bad r A C0 hr hAC covered active χ rho δ W0 cchart bad rlink hLive ht hδ hδt hχ
        cutF h (fun _=>⟨rfl,rfl,rfl⟩) x hx z.1 (hd.trans hRad) hs'⟩
  · intro q hq z hz hs
    by_contra hm
    apply hz
    let x:=actualOldSignedCoarseAnchor432 cutC h q.1.1
    have hqA:q.1∈Ac:=hAff (Finset.mem_product.mp hq).1
    have hx:actualInnerMask sites r A x=true:=(Finset.mem_filter.mp hqA).2
    have hd:=actualOldRegisteredMnPhysicalCut432 S step row v
      (actualOldOrdinarySignedNativeField432 N cutF U h) (actualOldOrdinarySignedNativeField432 N cutF Ubar h)
      (actualOldOrdinarySignedNativeField432 M cutC W h) (actualOldOrdinarySignedNativeField432 M cutC Q h)
      R cutC h z q hm
    rw [dist_comm] at hd
    have hd':dist x (actualOldSignedCoarseAnchor432 cutC h z.1.1)≤18*r:=by
      exact hd.trans (by linarith)
    have hs':2*W0*X0.t<chord (X0.noiseGroup (actualOldOrdinarySignedNativeStored432 cutC h z.1)):=by
      rw [←actualOldRegisteredSignedNoiseChord432 X0 Xh cutC h (fun _=>rfl) (fun _=>rfl) rfl rfl]
      exact hs
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,actualOldSignedStrongNoiseBoxOwn432 X0 step.L
      Sf Sn Bad r A C0 hr hAC covered active χ rho δ W0 cchart bad rlink hLive ht hW hχ
      cutC h (fun _=>rfl) x hx z.1 hd' hs'⟩

end
end Step17Source.Occupied.Marked
