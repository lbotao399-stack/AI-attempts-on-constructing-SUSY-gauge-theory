import ActualOldNativeAffectedWeakFaceRoster432

/-! Component-local p117 count restricted to the actual assigned
coarse rows and actual input component roster. The component
registration must guarantee that each genuinely affected assigned
row has a very-large witness in that same component. This is not
inferred from global affectedness and prevents replacing |A| by
volume. All geometry and thresholds use the same registered X. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualNativeFaceSelectorBall851 XuGap.ActualPhysicalRowPriceBinding851
  XuGap.ActualNativeCurvatureChord851 XuGap.ActualU1GaugeAdmissionU01
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable (S:ActualDiagonalPoleSplit)(step:ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)
variable (v:ActualPhysicalRowScalars)(U Ubar:Config N.val)(W Q:Config M.val)(cut:ℕ)
local notation "X" => registeredOrdinaryInput S step row v U Ubar W Q cut
local notation "C" => RegisteredFace M.val
local notation "F" => RegisteredFace N.val
local notation "B" => RegisteredBond M.val

theorem actualOldNativeAffectedComponentCount432
    (assigned:Finset C)(fineComponent:Finset F)(noiseComponent:Finset B)(R T:ℝ)
    (hWitness:∀q∈assigned,¬actualOldNativeUnaffectedAnchor432 S step row v U Ubar W Q cut q.1 R T→
      (∃p∈fineComponent,T<chord ((X).fineGroup p) ∧
        ∃y∈physicalFineIncident X step.L p,(nativeSupDist (toNativeSite q.1) y:ℝ)≤R)∨
      (∃p∈noiseComponent,T<chord ((X).noiseGroup p) ∧
        ∃y∈physicalNoiseIncident X p,(nativeSupDist (toNativeSite q.1) y:ℝ)≤R)):
    (assigned\actualOldNativeCanonicalWeakFaceRoster432 S step row v U Ubar W Q cut R T).card≤
      24*(2*⌊R⌋₊+1)^4*(fineComponent∩actualOldNativeVeryLargeFine432 S step row v U Ubar W Q cut T).card+
      12*(2*⌊R⌋₊+1)^4*(noiseComponent∩actualOldNativeVeryLargeNoise432 S step row v U Ubar W Q cut T).card:=by
  classical
  let b:=⌊R⌋₊
  let AF:=fineComponent∩actualOldNativeVeryLargeFine432 S step row v U Ubar W Q cut T
  let AN:=noiseComponent∩actualOldNativeVeryLargeNoise432 S step row v U Ubar W Q cut T
  let Fball:=fun p:F=>(physicalFineIncident X step.L p).biUnion (actualOldNativeAffectedSiteBall432 b)
  let Nball:=fun p:B=>(physicalNoiseIncident X p).biUnion (actualOldNativeAffectedSiteBall432 b)
  let Bf:=AF.biUnion Fball
  let Bn:=AN.biUnion Nball
  have hSub:assigned\actualOldNativeCanonicalWeakFaceRoster432 S step row v U Ubar W Q cut R T⊆
      (Bf∪Bn).product (Finset.univ:Finset HistTwo):=by
    intro q hq
    obtain ⟨hass,hweak⟩:=Finset.mem_sdiff.mp hq
    have hneg:¬actualOldNativeUnaffectedAnchor432 S step row v U Ubar W Q cut q.1 R T:=
      fun h=>hweak ((actualOldNativeCanonicalWeakFaceRosterMem432 S step row v U Ubar W Q cut R T q).2 h)
    apply Finset.mem_product.mpr
    refine ⟨?_,Finset.mem_univ _⟩
    rcases hWitness q hass hneg with ⟨p,hp,hT,y,hy,hdy⟩|⟨p,hp,hT,y,hy,hdy⟩
    · apply Finset.mem_union_left
      exact Finset.mem_biUnion.mpr ⟨p,Finset.mem_inter.mpr ⟨hp,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hT⟩⟩,
        Finset.mem_biUnion.mpr ⟨y,hy,actualOldNativeAffectedSiteInBall432 b y q.1 (Nat.le_floor hdy)⟩⟩
    · apply Finset.mem_union_right
      exact Finset.mem_biUnion.mpr ⟨p,Finset.mem_inter.mpr ⟨hp,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hT⟩⟩,
        Finset.mem_biUnion.mpr ⟨y,hy,actualOldNativeAffectedSiteInBall432 b y q.1 (Nat.le_floor hdy)⟩⟩
  have hFcard(p:F): (Fball p).card≤4*(2*b+1)^4:=by
    have hi:(physicalFineIncident X step.L p).card≤4:=by unfold physicalFineIncident;exact Finset.card_le_four
    exact (Finset.card_biUnion_le_card_mul _ _ _ (fun y _=>actualOldNativeAffectedSiteBallCard432 b y)).trans
      (Nat.mul_le_mul_right _ hi)
  have hNcard(p:B): (Nball p).card≤2*(2*b+1)^4:=by
    have hi:(physicalNoiseIncident X p).card≤2:=by unfold physicalNoiseIncident;exact Finset.card_le_two
    exact (Finset.card_biUnion_le_card_mul _ _ _ (fun y _=>actualOldNativeAffectedSiteBallCard432 b y)).trans
      (Nat.mul_le_mul_right _ hi)
  have hF:=Finset.card_biUnion_le_card_mul AF Fball _ (fun p _=>hFcard p)
  have hN:=Finset.card_biUnion_le_card_mul AN Nball _ (fun p _=>hNcard p)
  have hcount:(Bf∪Bn).card≤AF.card*(4*(2*b+1)^4)+AN.card*(2*(2*b+1)^4):=
    (Finset.card_union_le _ _).trans (Nat.add_le_add hF hN)
  have hc:=Finset.card_product (Bf∪Bn) (Finset.univ:Finset HistTwo)
  have hor:Fintype.card HistTwo=6:=by decide
  rw [Finset.card_univ,hor] at hc
  calc
    _≤((Bf∪Bn).product (Finset.univ:Finset HistTwo)).card:=Finset.card_le_card hSub
    _=(Bf∪Bn).card*6:=hc
    _≤(AF.card*(4*(2*b+1)^4)+AN.card*(2*(2*b+1)^4))*6:=Nat.mul_le_mul_right _ hcount
    _=_:=by dsimp [AF,AN,b];ring
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeAffectedComponentCount432
