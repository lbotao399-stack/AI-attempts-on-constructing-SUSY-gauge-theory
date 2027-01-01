import ActualOldSignedAffectedWitnessCount432

/-! Literal actual live owner physical affected count. No aggregate hCount. Source-only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Reindex
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualPhysicalRowPriceBinding851 XuGap.ActualNativeCurvatureChord851
  XuGap.ActualInnerOwnerRefinement851 XuGap.ActualChosenSeedSector851
  XuGap.ActualGeneratedOwnerModulus851 XuGap.NativeSchwartz XuGap.ActualAffectedCoarseBoxPrice851
  XuGap.ActualVeryLargeSeedPrice851
noncomputable section
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
local notation "H" => ActualFirstSignedChannel432
local notation "F" => RegisteredFace N.val
local notation "B" => RegisteredBond M.val
local notation "C" => RegisteredFace M.val
local notation "I" => Input (n:=N.val)(m:=M.val)(F:=F)(B:=B)(C:=C)(K:=RegisteredComplement M.val)
variable (X0 Xh:I)(cutF:Paper.Lattice N)(cutC:Paper.Lattice M)(h:H)
variable (hFine0:∀q,X0.fx q=q.1 ∧ X0.fμ q=orderedFaceAxis q.2 0 ∧ X0.fν q=orderedFaceAxis q.2 1)
variable (hFineh:∀q,Xh.fx q=q.1 ∧ Xh.fμ q=orderedFaceAxis q.2 0 ∧ Xh.fν q=orderedFaceAxis q.2 1)
variable (hBond0:∀q,X0.bond q=q)(hBondh:∀q,Xh.bond q=q)

variable (L:ℕ)(Sf:Finset F)(Sn:Finset B)(Bad:Finset (NativeSite M.val))
local notation "sites" => generatedSeedSites X0 L (fun x=>x) Sf Sn Bad
variable (r:ℝ)(A:ActualInnerComponent sites r)(C0:originalFullSeedComponent851 sites r)

variable (hr:0≤r)(hAC:A∈actualInnerOwnersOfFull sites r C0)
variable (covered:Site N.val→Bool)(active:Link N.val→Bool)
local notation "Pr" => ActualOldOwnerProfileKey432 F B N.val
local notation "queries" => generatedProfileRows sites r C0
  actualOldOwnerProfileKind432 (actualOldOwnerProfileAnchors432 X0 L covered active)
variable (χ rho:ℝ→ℝ)(δ W cchart:ℝ)(bad:Site N.val→Bool)(rlink:Link N.val→ℝ)
variable (hLive:∀l∈queries,actualOldOwnerProfileValue432 X0 χ rho δ W cchart Sf Sn covered bad active rlink l≠0)
variable (ht:0<X0.t)(hδ:0<δ)(hδt:2*δ≤1)(hW:0<W)(hχ:∀u,4≤u→χ u=0)
variable (htSame:Xh.t=X0.t)
variable (hU:Xh.U=actualOldOrdinarySignedNativeField432 N cutF X0.U h)
variable (hV:Xh.V=actualOldOrdinarySignedNativeField432 M cutC X0.V h)
variable (hQ:Xh.Q=actualOldOrdinarySignedNativeField432 M cutC X0.Q h)


local notation "Af" => actualOldSignedInnerFine432 X0 cutF h L Sf Sn Bad r A
local notation "Ab" => actualOldSignedInnerNoise432 X0 cutC h L Sf Sn Bad r A
local notation "Ac" => actualOldSignedInnerCoarse432 X0 cutC h L Sf Sn Bad r A

theorem actualOldSignedAffectedCountFromLive432 (D:ℕ)(T:ℝ)(hD:(D:ℝ)≤18*r)
    (hT:Xh.t≤T)(hWT:2*W*Xh.t≤T):
    (actualOldSignedAffectedFace432 Xh L cutF cutC h Ac D T).card≤
      (6*(2*D+1)^4)*((veryFine Xh Af T).card+(veryNoise Xh Ab T).card):=by
  apply actualOldSignedAffectedCount432 Xh L cutF cutC h Af Ab Ac D T
  · intro q hq p hp hd
    let x:=actualOldSignedCoarseAnchor432 cutC h q.1
    have hx:actualInnerMask sites r A x=true:=(Finset.mem_filter.mp hq).2
    have hd':dist x (actualOldSignedFineAnchor432 (M:=M) L cutF h p.1)≤18*r:=
      (show dist x (actualOldSignedFineAnchor432 (M:=M) L cutF h p.1)≤(D:ℝ) by exact_mod_cast hd).trans hD
    have hs:=hT.trans_lt hp
    rw [htSame,actualOldRegisteredSignedFineChord432 X0 Xh cutF h hFine0 hFineh hU] at hs
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,actualOldSignedStrongFineBoxOwn432 X0 L Sf Sn Bad
      r A C0 hr hAC covered active χ rho δ W cchart bad rlink hLive ht hδ hδt hχ cutF h hFine0
      x hx p hd' hs⟩
  · intro q hq b hb hd
    let x:=actualOldSignedCoarseAnchor432 cutC h q.1
    have hx:actualInnerMask sites r A x=true:=(Finset.mem_filter.mp hq).2
    have hd':dist x (actualOldSignedCoarseAnchor432 cutC h b.1)≤18*r:=
      (show dist x (actualOldSignedCoarseAnchor432 cutC h b.1)≤(D:ℝ) by exact_mod_cast hd).trans hD
    have hs:=hWT.trans_lt hb
    rw [htSame,actualOldRegisteredSignedNoiseChord432 X0 Xh cutC h hBond0 hBondh hV hQ] at hs
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,actualOldSignedStrongNoiseBoxOwn432 X0 L Sf Sn Bad
      r A C0 hr hAC covered active χ rho δ W cchart bad rlink hLive ht hW hχ cutC h hBond0
      x hx b hd' hs⟩

end
end Step17Source.Occupied.Marked
