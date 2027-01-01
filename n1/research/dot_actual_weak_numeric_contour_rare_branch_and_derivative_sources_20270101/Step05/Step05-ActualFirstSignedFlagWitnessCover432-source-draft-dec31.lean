import Step05ActualFirstSignedFlagIncidenceOwn432

/-! Actual first original H2 flag cover using the transported true
4-tile physical Box and soft noise boundary. A third-range flag must
have a very-large input in the same actual energy component, with
actual fixed K+8 / 8 incidence radii. No old single-grid Box. -/
namespace Step17Source.Occupied.HardTwo
open Step17Source.Occupied.Marked Step17Source.Occupied.Reindex
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualPhysicalRowPriceBinding851 XuGap.ActualNativeCurvatureChord851
  XuGap.ActualInnerOwnerRefinement851 XuGap.ActualChosenSeedSector851
  XuGap.NativeSchwartz XuGap.ActualVeryLargeSeedPrice851 XuGap.ActualNativeFaceSelectorBall851
  XuGap.ActualOwnerAllFlaggedMagnitude851 XuGap.ActualOutputBadMagnitudeCoverage851
  XuGap.ActualAffectedCoarseBoxPrice851 XuGap.ActualNativeOwnerFineCount851
  XuGap.ActualNativeOwnerRawReserve851
noncomputable section
open scoped BigOperators
variable (N M:ℕ+)(L:ℕ)(cutF:Paper.Lattice(N*2))(cutN:Paper.Lattice N)(cutOut:Paper.Lattice M)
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
variable (r:ℝ)(A:ActualInnerComponent Sites r)(h:H)(K0:ℕ)
local notation "Own" => actualInnerMask Sites r A
local notation "AnchorF" => actualFirstRawSignedPhysicalOrientedAnchor432 N M L cutN cutF (cutN+1) h
local notation "AnchorB" => fun b:RB=>actualOldSignedCoarseAnchor432 cutOut h b.1
local notation "AnchorC" => fun q:C=>actualOldSignedCoarseAnchor432 cutOut h q.1
local notation "Af" => Finset.univ.filter (fun p:RF=>Own (AnchorF p)=true)
local notation "Ab" => Finset.univ.filter (fun b:RB=>Own (AnchorB b)=true)
local notation "Ac" => Finset.univ.filter (fun q:C=>Own (AnchorC q)=true)
local notation "box" => actualFirstSignedIdentityFineBox432 N M cutF cutN cutOut h
  (actualFirstRegisteredRawTiledBox432 N M cutF cutN L K0)
local notation "bd" => actualFirstSignedIdentityNoiseBox432 M cutOut h actualOldCoarseBoundarySet432

theorem actualFirstSignedThirdFlagWitness432
    (T δ k Rf Rn:ℝ)(hT:0≤T)(hk:0≤k)
    (hSmall:T*(Rf+Rn)≤δ)
    (hBox:∀q∈Ac,∀z:C×Fin 3,z.1=q→
      chord ((X h).coarseGroup z.1)≤fineBoxValue (X h) box k z+noiseBoxValue (X h) bd z)
    (hFr:∀z:C×Fin 3,∑ p:RF,|fineBoxCoef box k p z|≤Rf)
    (hNr:∀z:C×Fin 3,∑ b:RB,|noiseBoxCoef bd b z|≤Rn)
    (hOwnF:∀q∈Ac,∀p∈box q,T<chord ((X h).fineGroup p)→p∈Af)
    (hOwnB:∀q∈Ac,∀b∈bd q,T<chord ((X h).noiseGroup b)→b∈Ab)
    (q:C)(hq:q∈Ac)(hδ:δ<chord ((X h).coarseGroup q)):
    (∃p∈veryFine (X h) Af T,p∈box q)∨(∃b∈veryNoise (X h) Ab T,b∈bd q):=by
  classical
  by_contra hn
  have hf:∀p∈box q,chord ((X h).fineGroup p)≤T:=by
    intro p hp
    by_contra! hs
    exact hn (Or.inl ⟨p,Finset.mem_filter.mpr ⟨hOwnF q hq p hp hs,hs⟩,hp⟩)
  have hb:∀b∈bd q,chord ((X h).noiseGroup b)≤T:=by
    intro b hp
    by_contra! hs
    exact hn (Or.inr ⟨b,Finset.mem_filter.mpr ⟨hOwnB q hq b hp hs,hs⟩,hp⟩)
  have h1:fineBoxValue (X h) box k (q,0)≤T*Rf:=by
    calc
      _≤∑ p:RF,|fineBoxCoef box k p (q,0)|*chord ((X h).fineGroup p):=
        (le_abs_self _).trans (actualFineBoxSource (X h) box k hk (q,0))
      _≤∑ p:RF,|fineBoxCoef box k p (q,0)|*T:=by
        apply Finset.sum_le_sum
        intro p _
        by_cases hp:p∈box q
        · exact mul_le_mul_of_nonneg_left (hf p hp) (abs_nonneg _)
        · simp [fineBoxCoef,hp]
      _≤T*Rf:=by rw [←Finset.sum_mul,mul_comm]; exact mul_le_mul_of_nonneg_left (hFr _) hT
  have h2:noiseBoxValue (X h) bd (q,0)≤T*Rn:=by
    calc
      _≤∑ b:RB,|noiseBoxCoef bd b (q,0)|*chord ((X h).noiseGroup b):=
        (le_abs_self _).trans (actualNoiseBoxSource (X h) bd (q,0))
      _≤∑ b:RB,|noiseBoxCoef bd b (q,0)|*T:=by
        apply Finset.sum_le_sum
        intro b _
        by_cases hb0:b∈bd q
        · exact mul_le_mul_of_nonneg_left (hb b hb0) (abs_nonneg _)
        · simp [noiseBoxCoef,hb0]
      _≤T*Rn:=by rw [←Finset.sum_mul,mul_comm]; exact mul_le_mul_of_nonneg_left (hNr _) hT
  linarith [hBox q hq (q,0) rfl]

def actualFirstFlagMedWitness432(q:C):Finset (NativeSite M.val):=actualSiteBall 4 (AnchorC q)
def actualFirstFlagFineWitness432(p:RF):Finset (NativeSite M.val):=actualSiteBall (K0+8) (AnchorF p)
def actualFirstFlagNoiseWitness432(b:RB):Finset (NativeSite M.val):=actualSiteBall 8 (AnchorB b)

theorem actualFirstSignedFlagCover432
    (hBad:Bad=actualOutputBadSites (X idH))
    (hShape0:∀q,(X idH).cx q=q.1∧(X idH).cμ q=orderedFaceAxis q.2 0∧(X idH).cν q=orderedFaceAxis q.2 1)
    (hShapeh:∀q,(X h).cx q=q.1∧(X h).cμ q=orderedFaceAxis q.2 0∧(X h).cν q=orderedFaceAxis q.2 1)
    (hV:(X h).V=actualOldOrdinarySignedNativeField432 M cutOut (X idH).V h)
    (ht:(X h).tc=(X idH).tc)(hr:1≤r)
    (T δ k Rf Rn:ℝ)(hT:0≤T)(hk:0≤k)(hSmall:T*(Rf+Rn)≤δ)
    (hBox:∀q∈Ac,∀z:C×Fin 3,z.1=q→chord ((X h).coarseGroup z.1)≤
      fineBoxValue (X h) box k z+noiseBoxValue (X h) bd z)
    (hFr:∀z:C×Fin 3,∑ p:RF,|fineBoxCoef box k p z|≤Rf)
    (hNr:∀z:C×Fin 3,∑ b:RB,|noiseBoxCoef bd b z|≤Rn)
    (hOwnF:∀q∈Ac,∀p∈box q,T<chord ((X h).fineGroup p)→p∈Af)
    (hOwnB:∀q∈Ac,∀b∈bd q,T<chord ((X h).noiseGroup b)→b∈Ab):
    actualFirstInnerFlagSites432 N M L cutF cutN X Sf Sn Bad r A⊆
      ((mediumSet (X h) Ac δ).biUnion (actualFirstFlagMedWitness432 M cutOut h))∪
      ((veryFine (X h) Af T).biUnion (actualFirstFlagFineWitness432 N M L cutF cutN h K0))∪
      ((veryNoise (X h) Ab T).biUnion (actualFirstFlagNoiseWitness432 M cutOut h)):=by
  classical
  intro x hx
  obtain ⟨q,hq,hflag,hd⟩:=actualFirstSignedFlagIncidenceOwn432 N M L cutF cutN cutOut X Sf Sn Bad r A h
    hBad hShape0 hShapeh hV ht hr x hx
  by_cases hm:chord ((X h).coarseGroup q)≤δ
  · have hmed:q∈mediumSet (X h) Ac δ:=by simp [mediumSet,hq,hflag,hm]
    apply Finset.mem_union_left
    apply Finset.mem_union_left
    apply Finset.mem_biUnion.mpr
    refine ⟨q,hmed,distInBall 4 _ _ ?_⟩
    change (nativeSupDist _ _ :ℝ)≤4 at hd
    rw [nativeSupSymm] at hd
    exact_mod_cast hd
  · rcases actualFirstSignedThirdFlagWitness432 N M L cutF cutN cutOut X Sf Sn Bad r A h K0
      T δ k Rf Rn hT hk hSmall hBox hFr hNr hOwnF hOwnB q hq (lt_of_not_ge hm) with
      ⟨p,hp,hbox⟩|⟨b,hb,hbox⟩
    · apply Finset.mem_union_left
      apply Finset.mem_union_right
      apply Finset.mem_biUnion.mpr
      refine ⟨p,hp,distInBall (K0+8) _ _ ?_⟩
      have he:=actualFirstSignedTransportedRawBoxOwnerRadius432 N M L cutF cutN cutOut hNM h K0 q p hbox
      have hdist:dist (AnchorF p) x≤((K0+8:ℕ):ℝ):=by
        linarith [dist_triangle (AnchorF p) (AnchorC q) x,dist_comm x (AnchorC q)]
      exact_mod_cast hdist
    · apply Finset.mem_union_right
      apply Finset.mem_biUnion.mpr
      refine ⟨b,hb,distInBall 8 _ _ ?_⟩
      have he:=actualFirstSignedTransportedNoiseBoxOwnerRadius432 M cutOut h q b hbox
      have hdist:dist (AnchorB b) x≤8:=by
        linarith [dist_triangle (AnchorB b) (AnchorC q) x,dist_comm x (AnchorC q)]
      exact_mod_cast hdist

theorem actualFirstFlagWitnessCards432(q:C)(p:RF)(b:RB):
    (actualFirstFlagMedWitness432 M cutOut h q).card≤(2*(K0+8)+1)^4 ∧
    (actualFirstFlagFineWitness432 N M L cutF cutN h K0 p).card≤(2*(K0+8)+1)^4 ∧
    (actualFirstFlagNoiseWitness432 M cutOut h b).card≤(2*(K0+8)+1)^4:=by
  exact ⟨(ballCard 4 _).trans (Nat.pow_le_pow_left (by omega) _),
    ballCard (K0+8) _,(ballCard 8 _).trans (Nat.pow_le_pow_left (by omega) _)⟩

end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualFirstSignedFlagCover432
