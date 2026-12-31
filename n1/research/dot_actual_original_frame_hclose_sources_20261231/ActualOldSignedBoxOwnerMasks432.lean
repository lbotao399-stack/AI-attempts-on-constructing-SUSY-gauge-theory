import ActualOldSignedBoxChosenOwner432
import ActualOldNativeSignedStoredField432

/-! Actual registered six-row signed chart: raw fine field and same physical
raw V,Q are pulled by the actual signed link map. True Box owner sets
use physical oriented-start H2 mask, not positive lower key. Source-only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Reindex
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualPhysicalRowPriceBinding851 XuGap.ActualNativeCurvatureChord851
  XuGap.ActualInnerOwnerRefinement851 XuGap.ActualChosenSeedSector851
  XuGap.ActualGeneratedOwnerModulus851 XuGap.NativeSchwartz XuGap.ActualAffectedCoarseBoxPrice851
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

theorem actualOldRegisteredSignedFineChord432
    (hU:Xh.U=actualOldOrdinarySignedNativeField432 N cutF X0.U h)(p:F):
    chord (Xh.fineGroup p)=chord (X0.fineGroup (actualOldSignedNativeFace432 cutF h p)):=by
  obtain ⟨hx,hi,hj⟩:=hFineh p
  obtain ⟨hx0,hi0,hj0⟩:=hFine0 (actualOldSignedNativeFace432 cutF h p)
  unfold Input.fineGroup
  rw [hx,hi,hj,hx0,hi0,hj0,hU]
  exact actualOldNativeRegisteredGroupChordSigned432 cutF h X0.U p

theorem actualOldRegisteredSignedNoiseChord432
    (hV:Xh.V=actualOldOrdinarySignedNativeField432 M cutC X0.V h)
    (hQ:Xh.Q=actualOldOrdinarySignedNativeField432 M cutC X0.Q h)(b:B):
    chord (Xh.noiseGroup b)=chord (X0.noiseGroup (actualOldOrdinarySignedNativeStored432 cutC h b)):=by
  unfold Input.noiseGroup
  rw [hBondh b,hBond0 _,hV,hQ,actualOldNativeSignedStoredValue432,actualOldNativeSignedStoredValue432]
  by_cases hb:h.2 b.2
  · simp [hb]
  · simp [hb,actualOldReverseNoiseChord432]

variable (L:ℕ)(Sf:Finset F)(Sn:Finset B)(Bad:Finset (NativeSite M.val))
local notation "sites" => generatedSeedSites X0 L (fun x=>x) Sf Sn Bad
variable (r:ℝ)(A:ActualInnerComponent sites r)(C0:originalFullSeedComponent851 sites r)

def actualOldSignedInnerFine432:Finset F:=
  Finset.univ.filter (fun p=>actualInnerMask sites r A
    (actualOldSignedFineAnchor432 (M:=M) L cutF h p.1)=true)
def actualOldSignedInnerNoise432:Finset B:=
  Finset.univ.filter (fun b=>actualInnerMask sites r A
    (actualOldSignedCoarseAnchor432 cutC h b.1)=true)
def actualOldSignedInnerCoarse432:Finset C:=
  Finset.univ.filter (fun p=>actualInnerMask sites r A
    (actualOldSignedCoarseAnchor432 cutC h p.1)=true)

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

theorem actualOldSignedDirectBoxOwners432
    (R:ℕ)(hL:0<L)(hNM:N.val=L*M.val)(hodd:2*((L-1)/2)=L-1)(hR:(R:ℝ)≤18*r)(hbR:2≤18*r):
    (∀ q∈actualOldSignedInnerCoarse432 X0 cutC h L Sf Sn Bad r A,∀ p∈actualOldRegisteredFineBox432 L R q,
      Xh.t<chord (Xh.fineGroup p)→p∈actualOldSignedInnerFine432 X0 cutF h L Sf Sn Bad r A) ∧
    (∀ q∈actualOldSignedInnerCoarse432 X0 cutC h L Sf Sn Bad r A,∀ b∈actualOldCoarseBoundarySet432 q,
      2*W*Xh.t<chord (Xh.noiseGroup b)→b∈actualOldSignedInnerNoise432 X0 cutC h L Sf Sn Bad r A):=by
  constructor
  · intro q hq p hp hs
    let x:=actualOldSignedCoarseAnchor432 cutC h q.1
    have hx:actualInnerMask sites r A x=true:=(Finset.mem_filter.mp hq).2
    have hd:dist x (actualOldSignedFineAnchor432 (M:=M) L cutF h p.1)≤18*r:=
      (actualOldSignedFineBoxAnchorDist432 cutF cutC h L R hL hNM hodd q p hp).trans hR
    rw [htSame,actualOldRegisteredSignedFineChord432 X0 Xh cutF h hFine0 hFineh hU] at hs
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,actualOldSignedStrongFineBoxOwn432 X0 L Sf Sn Bad
      r A C0 hr hAC covered active χ rho δ W cchart bad rlink hLive ht hδ hδt hχ cutF h hFine0
      x hx p hd hs⟩
  · intro q hq b hb hs
    let x:=actualOldSignedCoarseAnchor432 cutC h q.1
    have hx:actualInnerMask sites r A x=true:=(Finset.mem_filter.mp hq).2
    have hd:dist x (actualOldSignedCoarseAnchor432 cutC h b.1)≤18*r:=
      (actualOldSignedBoundaryNoiseDist432 cutC h q b hb).trans hbR
    rw [htSame,actualOldRegisteredSignedNoiseChord432 X0 Xh cutC h hBond0 hBondh hV hQ] at hs
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,actualOldSignedStrongNoiseBoxOwn432 X0 L Sf Sn Bad
      r A C0 hr hAC covered active χ rho δ W cchart bad rlink hLive ht hW hχ cutC h hBond0
      x hx b hd hs⟩

/-- Actual affected transported nonzero source column, not arbitrary row.
Its true physical source displacement D comes from the original cut. -/
theorem actualOldSignedAffectedBoxOwners432
    {J:Type}(targets:Finset J)(anchor:J→NativeSite M.val)(P:(C×Fin 3)→J→ℝ)
    (R:ℕ)(D k:ℝ)(hL:0<L)(hNM:N.val=L*M.val)(hodd:2*((L-1)/2)=L-1)
    (hR:D+(R:ℝ)≤18*r)(hbR:D+2≤18*r)
    (hOwn:∀j∈targets,actualInnerMask sites r A (anchor j)=true)
    (hCut:∀j∈targets,∀z:C×Fin 3,P z j≠0→
      dist (anchor j) (actualOldSignedCoarseAnchor432 cutC h z.1.1)≤D):
    (∀j∈targets,∀p:F,p∉actualOldSignedInnerFine432 X0 cutF h L Sf Sn Bad r A→
      Xh.t<chord (Xh.fineGroup p)→∀z:C×Fin 3,P z j=0 ∨
      fineBoxCoef (actualOldRegisteredFineBox432 L R) k p z=0) ∧
    (∀j∈targets,∀b:B,b∉actualOldSignedInnerNoise432 X0 cutC h L Sf Sn Bad r A→
      2*W*Xh.t<chord (Xh.noiseGroup b)→∀z:C×Fin 3,P z j=0 ∨
      noiseBoxCoef actualOldCoarseBoundarySet432 b z=0):=by
  classical
  constructor
  · intro j hj p hp hs z
    by_cases hP:P z j=0
    · exact Or.inl hP
    · right
      unfold fineBoxCoef
      split
      · rename_i hBox
        exfalso
        apply hp
        have hd:dist (anchor j) (actualOldSignedFineAnchor432 (M:=M) L cutF h p.1)≤18*r:=by
          apply (dist_triangle _ (actualOldSignedCoarseAnchor432 cutC h z.1.1) _).trans
          exact (add_le_add (hCut j hj z hP)
            (actualOldSignedFineBoxAnchorDist432 cutF cutC h L R hL hNM hodd z.1 p hBox)).trans hR
        rw [htSame,actualOldRegisteredSignedFineChord432 X0 Xh cutF h hFine0 hFineh hU] at hs
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,actualOldSignedStrongFineBoxOwn432 X0 L Sf Sn Bad
          r A C0 hr hAC covered active χ rho δ W cchart bad rlink hLive ht hδ hδt hχ cutF h hFine0
          (anchor j) (hOwn j hj) p hd hs⟩
      · rfl
  · intro j hj b hb hs z
    by_cases hP:P z j=0
    · exact Or.inl hP
    · right
      unfold noiseBoxCoef
      split
      · rename_i hBox
        exfalso
        apply hb
        have hd:dist (anchor j) (actualOldSignedCoarseAnchor432 cutC h b.1)≤18*r:=by
          apply (dist_triangle _ (actualOldSignedCoarseAnchor432 cutC h z.1.1) _).trans
          exact (add_le_add (hCut j hj z hP)
            (actualOldSignedBoundaryNoiseDist432 cutC h z.1 b hBox)).trans hbR
        rw [htSame,actualOldRegisteredSignedNoiseChord432 X0 Xh cutC h hBond0 hBondh hV hQ] at hs
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,actualOldSignedStrongNoiseBoxOwn432 X0 L Sf Sn Bad
          r A C0 hr hAC covered active χ rho δ W cchart bad rlink hLive ht hW hχ cutC h hBond0
          (anchor j) (hOwn j hj) b hd hs⟩
      · rfl

end
end Step17Source.Occupied.Marked
