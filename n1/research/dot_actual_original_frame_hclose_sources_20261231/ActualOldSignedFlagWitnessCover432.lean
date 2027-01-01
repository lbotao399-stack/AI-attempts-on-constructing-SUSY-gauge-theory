import ActualOldSignedAffectedWitnessCount432
import ActualOldSignedFlagOwnerMagnitude432
import ActualOldRegisteredBoxColumnPrice432
import OriginalActualFlagWitnessShare851

/-! Actual output flag sites are the original physical Bad selected set,
not a sum over signed face occurrences. Each physical flag's own incident
failed face is in the signed inner mask; medium face or one truly
very-large input covers that flag. Source-only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualPhysicalRowPriceBinding851 XuGap.ActualNativeCurvatureChord851
  XuGap.ActualInnerOwnerRefinement851 XuGap.ActualChosenSeedSector851
  XuGap.NativeSchwartz XuGap.ActualVeryLargeSeedPrice851 XuGap.ActualNativeFaceSelectorBall851
  XuGap.ActualOwnerAllFlaggedMagnitude851 XuGap.ActualOutputBadMagnitudeCoverage851
  XuGap.ActualAffectedCoarseBoxPrice851 XuGap.ActualNativeOwnerFineCount851
  XuGap.ActualNativeOwnerRawReserve851
noncomputable section
open scoped BigOperators
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
local notation "F" => RegisteredFace N.val
local notation "B" => RegisteredBond M.val
local notation "C" => RegisteredFace M.val
local notation "I" => Input (n:=N.val)(m:=M.val)(F:=F)(B:=B)(C:=C)(K:=RegisteredComplement M.val)
variable (X0 Xh:I)(L:ℕ)(cutF:Paper.Lattice N)(cutC:Paper.Lattice M)(h:ActualFirstSignedChannel432)
variable (Sf:Finset F)(Sn:Finset B)(Bad:Finset (NativeSite M.val))
local notation "sites" => generatedSeedSites X0 L (fun x=>x) Sf Sn Bad
variable (r:ℝ)(A:ActualInnerComponent sites r)
local notation "Af" => actualOldSignedInnerFine432 X0 cutF h L Sf Sn Bad r A
local notation "Ab" => actualOldSignedInnerNoise432 X0 cutC h L Sf Sn Bad r A
local notation "Ac" => actualOldSignedInnerCoarse432 X0 cutC h L Sf Sn Bad r A

def actualOldInnerFlagSites432:Finset (NativeSite M.val):=
  Bad.filter (fun x=>actualInnerMask sites r A x=true)

theorem actualOldSignedFlagIncidenceOwn432
    (hBad:Bad=actualOutputBadSites X0)(hShape0:∀q,X0.cx q=q.1∧X0.cμ q=orderedFaceAxis q.2 0∧
      X0.cν q=orderedFaceAxis q.2 1)
    (hShapeh:∀q,Xh.cx q=q.1∧Xh.cμ q=orderedFaceAxis q.2 0∧Xh.cν q=orderedFaceAxis q.2 1)
    (hV:Xh.V=actualOldOrdinarySignedNativeField432 M cutC X0.V h)(ht:Xh.tc=X0.tc)(hr:1≤r)
    (x:NativeSite M.val)(hx:x∈actualOldInnerFlagSites432 X0 L Sf Sn Bad r A):
    ∃q∈Ac,Xh.tc<chord (Xh.coarseGroup q)∧dist x (actualOldSignedCoarseAnchor432 cutC h q.1)≤4:=by
  classical
  obtain ⟨hxBad,hxA⟩:=Finset.mem_filter.mp hx
  rw [hBad] at hxBad
  obtain ⟨f,hf,hinc⟩:=Finset.mem_biUnion.mp hxBad
  have hflag:X0.tc<chord (X0.coarseGroup f):=(Finset.mem_filter.mp hf).2
  let q: C:=(actualOldSignedNativeFaceEquiv432 cutC h).symm f
  have hq0:actualOldSignedNativeFace432 cutC h q=f:=(actualOldSignedNativeFaceEquiv432 cutC h).apply_symm_apply f
  let y:=actualOldSignedNativeOrientedStart432 cutC h q.1
  have hy:y∈actualOldPhysicalRegisteredFaceIncident432 f:=by
    rw [←hq0]
    exact actualOldSignedNativeFaceIncident432 cutC h q
  have hdist:dist x (toNativeSite f.1)≤2:=by
    obtain ⟨h0,h1,h2⟩:=hShape0 f
    simp only [outputFaceIncident,h0,h1,h2,Finset.mem_insert,Finset.mem_singleton] at hinc
    rcases hinc with hinc|hinc|hinc|hinc
    all_goals
      rw [hinc,dist_comm]
      apply actualOldPhysicalFaceIncidentDistance432
      simp [actualOldPhysicalRegisteredFaceIncident432]
  have hd:dist x (toNativeSite y)≤4:=
    (dist_triangle _ (toNativeSite f.1) _).trans
      (add_le_add hdist (actualOldPhysicalFaceIncidentDistance432 f y hy))
  have hySeed:∃s:actualChosenSeeds Sf Sn Bad,toNativeSite y∈sites s:=
    actualOldFlaggedIncidentSeed432 X0 Sf Sn Bad hBad sites
      (by intro s z hz;unfold generatedSeedSites;rw [hz];rfl)
      hShape0 f hflag y hy
  obtain ⟨s,hs⟩:=hySeed
  have hyA:actualInnerMask sites r A (toNativeSite y)=true:=
    actualOldChosenAnchorInnerMask432 sites r A (by linarith) x (toNativeSite y) s hxA hs
      (hd.trans (by linarith))
  refine ⟨q,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hyA⟩,?_,hd⟩
  rw [ht,actualOldRegisteredInputSignedChord432 X0 Xh cutC h hShape0 hShapeh hV,hq0]
  exact hflag

variable (R:ℕ)(T δ W k:ℝ)
local notation "box" => actualOldRegisteredFineBox432 L R
local notation "bd" => actualOldCoarseBoundarySet432
def actualOldFlagMedWitness432(q:C):Finset (NativeSite M.val):=
  actualSiteBall 4 (actualOldSignedCoarseAnchor432 cutC h q.1)
def actualOldFlagFineWitness432(p:F):Finset (NativeSite M.val):=
  actualSiteBall (R+4) (actualOldSignedFineAnchor432 (M:=M) L cutF h p.1)
def actualOldFlagNoiseWitness432(b:B):Finset (NativeSite M.val):=
  actualSiteBall 6 (actualOldSignedCoarseAnchor432 cutC h b.1)

theorem actualOldSignedThirdFlagWitness432
    (hL:0<L)(hNM:N.val=L*M.val)(hodd:2*((L-1)/2)=L-1)
    (hT:0≤T)(hk:0≤k)
    (hSmall:T*(k*(6*(L:ℝ)^4*(2*(R:ℝ)+1)^4)+4)≤δ)
    (hBox:∀q∈Ac,∀z:C×Fin 3,z.1=q→
      chord (Xh.coarseGroup z.1)≤fineBoxValue Xh box k z+noiseBoxValue Xh bd z)
    (hOwnF:∀q∈Ac,∀p∈box q,T<chord (Xh.fineGroup p)→p∈Af)
    (hOwnB:∀q∈Ac,∀b∈bd q,T<chord (Xh.noiseGroup b)→b∈Ab)
    (q:C)(hq:q∈Ac)(hδ:δ<chord (Xh.coarseGroup q)):
    (∃p∈veryFine Xh Af T,p∈box q)∨(∃b∈veryNoise Xh Ab T,b∈bd q):=by
  classical
  by_contra h
  have hf:∀p∈box q,chord (Xh.fineGroup p)≤T:=by
    intro p hp
    by_contra! hs
    exact h (Or.inl ⟨p,Finset.mem_filter.mpr ⟨hOwnF q hq p hp hs,hs⟩,hp⟩)
  have hb:∀b∈bd q,chord (Xh.noiseGroup b)≤T:=by
    intro b hp
    by_contra! hs
    exact h (Or.inr ⟨b,Finset.mem_filter.mpr ⟨hOwnB q hq b hp hs,hs⟩,hp⟩)
  have hcf:((box q).card:ℝ)≤6*(L:ℝ)^4*(2*(R:ℝ)+1)^4:=by
    exact_mod_cast actualOldRegisteredFineBoxCard432 L R hL hNM q
  have hcb:((bd q).card:ℝ)≤4:=by
    exact_mod_cast (Finset.card_image_le.trans (by simp): (bd q).card≤4)
  have h1:fineBoxValue Xh box k (q,0)≤T*(k*(6*(L:ℝ)^4*(2*(R:ℝ)+1)^4)):=by
    unfold fineBoxValue
    have hh:=Finset.sum_le_sum (s:=box q) (fun p hp=>mul_le_mul_of_nonneg_left (hf p hp) hk)
    simp [Finset.sum_const,nsmul_eq_mul] at hh
    nlinarith [mul_le_mul_of_nonneg_left hcf (mul_nonneg hk hT)]
  have h2:noiseBoxValue Xh bd (q,0)≤T*4:=by
    unfold noiseBoxValue
    have hh:=Finset.sum_le_sum (s:=bd q) hb
    simp [Finset.sum_const,nsmul_eq_mul] at hh
    nlinarith [mul_le_mul_of_nonneg_left hcb hT]
  linarith [hBox q hq (q,0) rfl]

theorem actualOldSignedFlagCover432
    (hBad:Bad=actualOutputBadSites X0)(hShape0:∀q,X0.cx q=q.1∧X0.cμ q=orderedFaceAxis q.2 0∧
      X0.cν q=orderedFaceAxis q.2 1)
    (hShapeh:∀q,Xh.cx q=q.1∧Xh.cμ q=orderedFaceAxis q.2 0∧Xh.cν q=orderedFaceAxis q.2 1)
    (hV:Xh.V=actualOldOrdinarySignedNativeField432 M cutC X0.V h)(ht:Xh.tc=X0.tc)(hr:1≤r)
    (hL:0<L)(hNM:N.val=L*M.val)(hodd:2*((L-1)/2)=L-1)(hT:0≤T)(hk:0≤k)
    (hSmall:T*(k*(6*(L:ℝ)^4*(2*(R:ℝ)+1)^4)+4)≤δ)
    (hBox:∀q∈Ac,∀z:C×Fin 3,z.1=q→
      chord (Xh.coarseGroup z.1)≤fineBoxValue Xh box k z+noiseBoxValue Xh bd z)
    (hOwnF:∀q∈Ac,∀p∈box q,T<chord (Xh.fineGroup p)→p∈Af)
    (hOwnB:∀q∈Ac,∀b∈bd q,T<chord (Xh.noiseGroup b)→b∈Ab):
    actualOldInnerFlagSites432 X0 L Sf Sn Bad r A⊆
      ((mediumSet Xh Ac δ).biUnion (actualOldFlagMedWitness432 cutC h))∪
      ((veryFine Xh Af T).biUnion (actualOldFlagFineWitness432 L cutF h R))∪
      ((veryNoise Xh Ab T).biUnion (actualOldFlagNoiseWitness432 cutC h)):=by
  classical
  intro x hx
  obtain ⟨q,hq,hflag,hd⟩:=actualOldSignedFlagIncidenceOwn432 X0 Xh L cutF cutC h Sf Sn Bad r A
    hBad hShape0 hShapeh hV ht hr x hx
  by_cases hm:chord (Xh.coarseGroup q)≤δ
  · have hmed:q∈mediumSet Xh Ac δ:=by simp [mediumSet,hq,hflag,hm]
    apply Finset.mem_union_left
    apply Finset.mem_union_left
    apply Finset.mem_biUnion.mpr
    refine ⟨q,hmed,distInBall 4 _ _ ?_⟩
    change (nativeSupDist _ _ :ℝ)≤4 at hd
    rw [nativeSupSymm] at hd
    exact_mod_cast hd
  · have hδ:δ<chord (Xh.coarseGroup q):=lt_of_not_ge hm
    rcases actualOldSignedThirdFlagWitness432 X0 Xh L cutF cutC h Sf Sn Bad r A R T δ k
      hL hNM hodd hT hk hSmall hBox hOwnF hOwnB q hq hδ with ⟨p,hp,hbox⟩|⟨b,hb,hbox⟩
    · apply Finset.mem_union_left
      apply Finset.mem_union_right
      apply Finset.mem_biUnion.mpr
      refine ⟨p,hp,distInBall (R+4) _ _ ?_⟩
      have he:=actualOldSignedFineBoxAnchorDist432 cutF cutC h L R hL hNM hodd q p hbox
      have hdist:dist (actualOldSignedFineAnchor432 (M:=M) L cutF h p.1) x≤((R+4:ℕ):ℝ):=by
        linarith [dist_triangle (actualOldSignedFineAnchor432 (M:=M) L cutF h p.1)
          (actualOldSignedCoarseAnchor432 cutC h q.1) x,dist_comm x (actualOldSignedCoarseAnchor432 cutC h q.1),
          dist_comm (actualOldSignedFineAnchor432 (M:=M) L cutF h p.1) (actualOldSignedCoarseAnchor432 cutC h q.1)]
      exact_mod_cast hdist
    · apply Finset.mem_union_right
      apply Finset.mem_biUnion.mpr
      refine ⟨b,hb,distInBall 6 _ _ ?_⟩
      have he:=actualOldSignedBoundaryNoiseDist432 cutC h q b hbox
      have hdist:dist (actualOldSignedCoarseAnchor432 cutC h b.1) x≤6:=by
        linarith [dist_triangle (actualOldSignedCoarseAnchor432 cutC h b.1)
          (actualOldSignedCoarseAnchor432 cutC h q.1) x,dist_comm x (actualOldSignedCoarseAnchor432 cutC h q.1),
          dist_comm (actualOldSignedCoarseAnchor432 cutC h b.1) (actualOldSignedCoarseAnchor432 cutC h q.1)]
      exact_mod_cast hdist

theorem actualOldFlagWitnessCards432 (q:C)(p:F)(b:B):
    (actualOldFlagMedWitness432 cutC h q).card≤(2*(R+6)+1)^4 ∧
    (actualOldFlagFineWitness432 L cutF h R p).card≤(2*(R+6)+1)^4 ∧
    (actualOldFlagNoiseWitness432 cutC h b).card≤(2*(R+6)+1)^4:=by
  exact ⟨(ballCard 4 _).trans (Nat.pow_le_pow_left (by omega) _),
    (ballCard (R+4) _).trans (Nat.pow_le_pow_left (by omega) _),
    (ballCard 6 _).trans (Nat.pow_le_pow_left (by omega) _)⟩

end
end Step17Source.Occupied.Marked
